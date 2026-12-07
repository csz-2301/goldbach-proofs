import Conjectures.Erdos.P1144.Part08
import Conjectures.Erdos.P1144.Part03
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.ConditionalProbability
import Conjectures.Erdos.P1144.Part01
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/SmoothRankinEstimate.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520

















noncomputable def smoothRankinEulerProduct (sigma : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-sigma))⁻¹


noncomputable def smoothRankinPrimeSum (sigma : ℝ) (y : ℕ) : ℝ :=
  ∑ p ∈ y.primesBelow, (p : ℝ) ^ (-sigma)



theorem smoothRankinEulerProduct_le_exp_primeSum
    {sigma : ℝ} (hsigma : 0 < sigma) (y : ℕ) :
    smoothRankinEulerProduct sigma y ≤
      Real.exp
        ((1 - (2 : ℝ) ^ (-sigma))⁻¹ * smoothRankinPrimeSum sigma y) := by
  classical
  let q : ℝ := (2 : ℝ) ^ (-sigma)
  have hqnonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hqlt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hsigma)
  have hden : 0 < 1 - q := sub_pos.mpr hqlt
  have hfactor (p : ℕ) (hp : p ∈ y.primesBelow) :
      (1 - (p : ℝ) ^ (-sigma))⁻¹ ≤
        Real.exp ((1 - q)⁻¹ * (p : ℝ) ^ (-sigma)) := by
    have hpprime : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
    have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    let x : ℝ := (p : ℝ) ^ (-sigma)
    have hxnonneg : 0 ≤ x := Real.rpow_nonneg hpPos.le _
    have hxq : x ≤ q := by
      dsimp [x, q]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
    have hdx : 0 < 1 - x := sub_pos.mpr (hxq.trans_lt hqlt)
    have hfrac : x / (1 - x) ≤ x / (1 - q) :=
      div_le_div_of_nonneg_left hxnonneg hden (by linarith)
    calc
      (1 - (p : ℝ) ^ (-sigma))⁻¹ = 1 + x / (1 - x) := by
        change (1 - x)⁻¹ = 1 + x / (1 - x)
        field_simp [hdx.ne']
        ring
      _ ≤ 1 + x / (1 - q) := by linarith
      _ ≤ Real.exp (x / (1 - q)) := by
        simpa [add_comm] using Real.add_one_le_exp (x / (1 - q))
      _ = Real.exp ((1 - q)⁻¹ * (p : ℝ) ^ (-sigma)) := by
        congr 1
        dsimp [x]
        ring
  unfold smoothRankinEulerProduct smoothRankinPrimeSum
  calc
    (∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-sigma))⁻¹)
        ≤ ∏ p ∈ y.primesBelow,
            Real.exp ((1 - q)⁻¹ * (p : ℝ) ^ (-sigma)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hpprime : p.Prime := Nat.prime_of_mem_primesBelow hp
        have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
        have hxq : (p : ℝ) ^ (-sigma) ≤ q :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
        have : 0 < 1 - (p : ℝ) ^ (-sigma) :=
          sub_pos.mpr (hxq.trans_lt hqlt)
        positivity
      · intro p hp
        exact hfactor p hp
    _ = Real.exp
        ((1 - q)⁻¹ * ∑ p ∈ y.primesBelow, (p : ℝ) ^ (-sigma)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
    _ = Real.exp
        ((1 - (2 : ℝ) ^ (-sigma))⁻¹ *
          ∑ p ∈ y.primesBelow, (p : ℝ) ^ (-sigma)) := by
      rfl

private theorem prime_rpow_rankin_eq
    {delta : ℝ} {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-(1 - delta)) =
      (p : ℝ) ^ delta * (p : ℝ)⁻¹ := by
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [show -(1 - delta) = delta - 1 by ring,
    Real.rpow_sub hpPos, Real.rpow_one, div_eq_mul_inv]




theorem smoothRankinPrimeSum_one_sub_le_split
    {delta : ℝ} (hdelta : 0 ≤ delta) {a y : ℕ} (hay : a ≤ y) :
    smoothRankinPrimeSum (1 - delta) y ≤
      (a : ℝ) ^ delta * primeReciprocalPrefix a +
        (y : ℝ) ^ delta * freshReciprocalSum a y := by
  classical
  have hsubset : y.primesBelow ⊆ (y + 1).primesBelow := by
    intro p hp
    have hpinfo := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, hpinfo.2⟩
  have henlarge :
      (∑ p ∈ y.primesBelow, (p : ℝ) ^ (-(1 - delta))) ≤
        ∑ p ∈ (y + 1).primesBelow, (p : ℝ) ^ (-(1 - delta)) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
      intro p _hp _hnot
      exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hlow :
      (∑ p ∈ (a + 1).primesBelow, (p : ℝ) ^ (-(1 - delta))) ≤
        (a : ℝ) ^ delta * primeReciprocalPrefix a := by
    unfold primeReciprocalPrefix
    rw [Finset.mul_sum]
    gcongr with p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hpa : p ≤ a := Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp).1
    rw [prime_rpow_rankin_eq hpprime]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast hpa) hdelta)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hhigh :
      (∑ p ∈ freshPrimes a y, (p : ℝ) ^ (-(1 - delta))) ≤
        (y : ℝ) ^ delta * freshReciprocalSum a y := by
    unfold freshReciprocalSum
    rw [Finset.mul_sum]
    gcongr with p hp
    have hpinfo := mem_freshPrimes.mp hp
    rw [prime_rpow_rankin_eq hpinfo.1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg p)
        (by exact_mod_cast hpinfo.2.2) hdelta)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
  unfold smoothRankinPrimeSum
  calc
    (∑ p ∈ y.primesBelow, (p : ℝ) ^ (-(1 - delta)))
        ≤ ∑ p ∈ (y + 1).primesBelow,
            (p : ℝ) ^ (-(1 - delta)) := henlarge
    _ = (∑ p ∈ (a + 1).primesBelow,
            (p : ℝ) ^ (-(1 - delta))) +
          ∑ p ∈ freshPrimes a y, (p : ℝ) ^ (-(1 - delta)) := by
      rw [primesBelow_succ_eq_union_freshPrimes hay,
        sum_union (primesBelow_succ_disjoint_freshPrimes a y)]
    _ ≤ (a : ℝ) ^ delta * primeReciprocalPrefix a +
          (y : ℝ) ^ delta * freshReciprocalSum a y :=
      (add_le_add) hlow hhigh



theorem primeReciprocalPrefix_le_of_primeCountingUpperBound
    {C : ℝ} {N a : ℕ}
    (hC : 0 ≤ C) (hP : PrimeCountingUpperBound C N)
    (hNa : N ≤ a) (hN : 2 ≤ N) :
    primeReciprocalPrefix a ≤
      primeReciprocalPrefix N +
        C * (logLogNat a - logLogNat N) +
          2 * C / Real.log (N : ℝ) := by
  have heq := freshReciprocalSum_eq_prefix_sub hNa
  have hfresh := freshReciprocalSum_le_of_primeCountingUpperBound
    hC hP (le_refl N) hN hNa
  linarith [heq]


theorem smoothRankinPrimeSum_one_sub_le_chebyshevSplit
    {delta C : ℝ} (hdelta : 0 ≤ delta) {N a y : ℕ}
    (hC : 0 ≤ C) (hP : PrimeCountingUpperBound C N)
    (hN : 2 ≤ N) (hNa : N ≤ a) (hay : a ≤ y) :
    smoothRankinPrimeSum (1 - delta) y ≤
      (a : ℝ) ^ delta *
          (primeReciprocalPrefix N +
            C * (logLogNat a - logLogNat N) +
              2 * C / Real.log (N : ℝ)) +
        (y : ℝ) ^ delta *
          (C * (logLogNat y - logLogNat a) +
            2 * C / Real.log (a : ℝ)) := by
  have hprefix := primeReciprocalPrefix_le_of_primeCountingUpperBound
    hC hP hNa hN
  have hfresh := freshReciprocalSum_le_of_primeCountingUpperBound
    hC hP hNa (hN.trans hNa) hay
  calc
    smoothRankinPrimeSum (1 - delta) y ≤
        (a : ℝ) ^ delta * primeReciprocalPrefix a +
          (y : ℝ) ^ delta * freshReciprocalSum a y :=
      smoothRankinPrimeSum_one_sub_le_split hdelta hay
    _ ≤ (a : ℝ) ^ delta *
          (primeReciprocalPrefix N +
            C * (logLogNat a - logLogNat N) +
              2 * C / Real.log (N : ℝ)) +
        (y : ℝ) ^ delta *
          (C * (logLogNat y - logLogNat a) +
            2 * C / Real.log (a : ℝ)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hprefix (Real.rpow_nonneg (Nat.cast_nonneg a) _))
        (mul_le_mul_of_nonneg_left hfresh (Real.rpow_nonneg (Nat.cast_nonneg y) _))



theorem smoothRankinEulerProduct_one_sub_le_chebyshevSplit
    {delta C : ℝ} (hdelta : 0 ≤ delta) (hdeltaOne : delta < 1)
    {N a y : ℕ} (hC : 0 ≤ C) (hP : PrimeCountingUpperBound C N)
    (hN : 2 ≤ N) (hNa : N ≤ a) (hay : a ≤ y) :
    smoothRankinEulerProduct (1 - delta) y ≤
      Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
        ((a : ℝ) ^ delta *
            (primeReciprocalPrefix N +
              C * (logLogNat a - logLogNat N) +
                2 * C / Real.log (N : ℝ)) +
          (y : ℝ) ^ delta *
            (C * (logLogNat y - logLogNat a) +
              2 * C / Real.log (a : ℝ)))) := by
  have hsigma : 0 < 1 - delta := sub_pos.mpr hdeltaOne
  have hq : 0 < (1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ := by
    rw [inv_pos, sub_pos]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hsigma)
  calc
    smoothRankinEulerProduct (1 - delta) y ≤
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          smoothRankinPrimeSum (1 - delta) y) :=
      smoothRankinEulerProduct_le_exp_primeSum hsigma y
    _ ≤ Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
        ((a : ℝ) ^ delta *
            (primeReciprocalPrefix N +
              C * (logLogNat a - logLogNat N) +
                2 * C / Real.log (N : ℝ)) +
          (y : ℝ) ^ delta *
            (C * (logLogNat y - logLogNat a) +
              2 * C / Real.log (a : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (smoothRankinPrimeSum_one_sub_le_chebyshevSplit
          hdelta hC hP hN hNa hay) hq.le




theorem card_smoothNumbersUpTo_le_rankinChebyshevSplit
    {delta C : ℝ} (hdelta : 0 ≤ delta) (hdeltaOne : delta < 1)
    (z : ℕ) {N a y : ℕ} (hC : 0 ≤ C)
    (hP : PrimeCountingUpperBound C N)
    (hN : 2 ≤ N) (hNa : N ≤ a) (hay : a ≤ y) :
    ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
      (z : ℝ) ^ (1 - delta) *
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          ((a : ℝ) ^ delta *
              (primeReciprocalPrefix N +
                C * (logLogNat a - logLogNat N) +
                  2 * C / Real.log (N : ℝ)) +
            (y : ℝ) ^ delta *
              (C * (logLogNat y - logLogNat a) +
                2 * C / Real.log (a : ℝ)))) := by
  calc
    ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
        (z : ℝ) ^ (1 - delta) * smoothRankinEulerProduct (1 - delta) y := by
      simpa [smoothRankinEulerProduct] using
        card_smoothNumbersUpTo_le_rankinProduct
          (sub_pos.mpr hdeltaOne) z y
    _ ≤ (z : ℝ) ^ (1 - delta) *
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          ((a : ℝ) ^ delta *
              (primeReciprocalPrefix N +
                C * (logLogNat a - logLogNat N) +
                  2 * C / Real.log (N : ℝ)) +
            (y : ℝ) ^ delta *
              (C * (logLogNat y - logLogNat a) +
                2 * C / Real.log (a : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left
        (smoothRankinEulerProduct_one_sub_le_chebyshevSplit
          hdelta hdeltaOne hC hP hN hNa hay)
        (Real.rpow_nonneg (Nat.cast_nonneg z) _)











theorem logLogNat_two_pow_eq {m : ℕ} (hm : 0 < m) :
    logLogNat (2 ^ m) =
      Real.log (m : ℝ) + Real.log (Real.log 2) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlogTwo : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num)).ne'
  unfold logLogNat
  rw [show (((2 ^ m : ℕ) : ℝ)) = (2 : ℝ) ^ m by norm_cast,
    Real.log_pow, Real.log_mul hmR hlogTwo]

theorem logLogNat_two_pow_two_mul_sub {m : ℕ} (hm : 0 < m) :
    logLogNat (2 ^ (2 * m)) - logLogNat (2 ^ m) = Real.log 2 := by
  rw [logLogNat_two_pow_eq (by omega : 0 < 2 * m), logLogNat_two_pow_eq hm]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hmR]
  ring


theorem smoothRankinEulerProduct_one_sub_le_chebyshevHalfPower
    {delta C : ℝ} (hdelta : 0 ≤ delta) (hdeltaOne : delta < 1)
    {N m : ℕ} (hm : 0 < m) (hC : 0 ≤ C)
    (hP : PrimeCountingUpperBound C N) (hN : 2 ≤ N)
    (hNm : N ≤ 2 ^ m) :
    smoothRankinEulerProduct (1 - delta) (2 ^ (2 * m)) ≤
      Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
        (((2 ^ m : ℕ) : ℝ) ^ delta *
            (primeReciprocalPrefix N +
              C * (logLogNat (2 ^ m) - logLogNat N) +
                2 * C / Real.log (N : ℝ)) +
          (((2 ^ (2 * m) : ℕ) : ℝ) ^ delta *
            (C * Real.log 2 +
              2 * C / Real.log ((2 ^ m : ℕ) : ℝ))))) := by
  have hay : 2 ^ m ≤ 2 ^ (2 * m) := by
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := smoothRankinEulerProduct_one_sub_le_chebyshevSplit
    hdelta hdeltaOne hC hP hN hNm hay
  rw [logLogNat_two_pow_two_mul_sub hm] at h
  exact h


theorem card_smoothNumbersUpTo_le_rankinChebyshevHalfPower
    {delta C : ℝ} (hdelta : 0 ≤ delta) (hdeltaOne : delta < 1)
    (z : ℕ) {N m : ℕ} (hm : 0 < m) (hC : 0 ≤ C)
    (hP : PrimeCountingUpperBound C N) (hN : 2 ≤ N)
    (hNm : N ≤ 2 ^ m) :
    ((Nat.smoothNumbersUpTo z (2 ^ (2 * m))).card : ℝ) ≤
      (z : ℝ) ^ (1 - delta) *
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          (((2 ^ m : ℕ) : ℝ) ^ delta *
              (primeReciprocalPrefix N +
                C * (logLogNat (2 ^ m) - logLogNat N) +
                  2 * C / Real.log (N : ℝ)) +
            (((2 ^ (2 * m) : ℕ) : ℝ) ^ delta *
              (C * Real.log 2 +
                2 * C / Real.log ((2 ^ m : ℕ) : ℝ))))) := by
  have hay : 2 ^ m ≤ 2 ^ (2 * m) := by
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := card_smoothNumbersUpTo_le_rankinChebyshevSplit
    hdelta hdeltaOne z hC hP hN hNm hay
  rw [logLogNat_two_pow_two_mul_sub hm] at h
  exact h

theorem card_smoothNumbersUpTo_mono_smoothness
    (z : ℕ) {y Y : ℕ} (hyY : y ≤ Y) :
    (Nat.smoothNumbersUpTo z y).card ≤
      (Nat.smoothNumbersUpTo z Y).card := by
  apply Finset.card_le_card
  intro n hn
  rw [Nat.mem_smoothNumbersUpTo] at hn ⊢
  exact ⟨hn.1, Nat.smoothNumbers_mono hyY hn.2⟩




theorem card_smoothNumbersUpTo_le_rankinChebyshevHalfPower_of_le
    {delta C : ℝ} (hdelta : 0 ≤ delta) (hdeltaOne : delta < 1)
    (z y : ℕ) {N m : ℕ} (hy : y ≤ 2 ^ (2 * m)) (hm : 0 < m)
    (hC : 0 ≤ C) (hP : PrimeCountingUpperBound C N) (hN : 2 ≤ N)
    (hNm : N ≤ 2 ^ m) :
    ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
      (z : ℝ) ^ (1 - delta) *
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          (((2 ^ m : ℕ) : ℝ) ^ delta *
              (primeReciprocalPrefix N +
                C * (logLogNat (2 ^ m) - logLogNat N) +
                  2 * C / Real.log (N : ℝ)) +
            (((2 ^ (2 * m) : ℕ) : ℝ) ^ delta *
              (C * Real.log 2 +
                2 * C / Real.log ((2 ^ m : ℕ) : ℝ))))) := by
  calc
    ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
        (Nat.smoothNumbersUpTo z (2 ^ (2 * m))).card := by
      exact_mod_cast card_smoothNumbersUpTo_mono_smoothness z hy
    _ ≤ (z : ℝ) ^ (1 - delta) *
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          (((2 ^ m : ℕ) : ℝ) ^ delta *
              (primeReciprocalPrefix N +
                C * (logLogNat (2 ^ m) - logLogNat N) +
                  2 * C / Real.log (N : ℝ)) +
            (((2 ^ (2 * m) : ℕ) : ℝ) ^ delta *
              (C * Real.log 2 +
                2 * C / Real.log ((2 ^ m : ℕ) : ℝ))))) :=
      card_smoothNumbersUpTo_le_rankinChebyshevHalfPower
        hdelta hdeltaOne z hm hC hP hN hNm

theorem two_pow_cutoff_succ_le_halfPower (E : ℕ) :
    2 ^ E + 1 ≤ 2 ^ (2 * (E / 2 + 1)) := by
  have hone : 1 ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have hexp : E + 1 ≤ 2 * (E / 2 + 1) := by omega
  calc
    2 ^ E + 1 ≤ 2 ^ E + 2 ^ E := Nat.add_le_add_left hone _
    _ = 2 ^ (E + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (2 * (E / 2 + 1)) :=
      Nat.pow_le_pow_right (by norm_num) hexp

theorem self_le_two_pow_half_add_one (n : ℕ) :
    n ≤ 2 ^ (n / 2 + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n ≤ 3
      · interval_cases n <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        have hprev : n - 2 < n := by omega
        have hih := ih (n - 2) hprev
        have hdiv : n / 2 + 1 = (n - 2) / 2 + 2 := by omega
        rw [hdiv, show (n - 2) / 2 + 2 = ((n - 2) / 2 + 1) + 1 by omega,
          pow_succ]
        calc
          n ≤ 2 * (n - 2) := by omega
          _ ≤ 2 * 2 ^ ((n - 2) / 2 + 1) := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ ((n - 2) / 2 + 1) * 2 := by ring

theorem le_two_pow_half_add_one_of_le {N E : ℕ} (hNE : N ≤ E) :
    N ≤ 2 ^ (E / 2 + 1) := by
  calc
    N ≤ 2 ^ (N / 2 + 1) := self_le_two_pow_half_add_one N
    _ ≤ 2 ^ (E / 2 + 1) := by
      exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right
        (Nat.div_le_div_right hNE) 1)




theorem card_smoothNumbersUpTo_two_pow_succ_le_rankinChebyshev
    {delta C : ℝ} (hdelta : 0 ≤ delta) (hdeltaOne : delta < 1)
    (z E : ℕ) {N : ℕ} (hC : 0 ≤ C)
    (hP : PrimeCountingUpperBound C N) (hN : 2 ≤ N)
    (hNE : N ≤ 2 ^ (E / 2 + 1)) :
    ((Nat.smoothNumbersUpTo z (2 ^ E + 1)).card : ℝ) ≤
      (z : ℝ) ^ (1 - delta) *
        Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
          (((2 ^ (E / 2 + 1) : ℕ) : ℝ) ^ delta *
              (primeReciprocalPrefix N +
                C * (logLogNat (2 ^ (E / 2 + 1)) - logLogNat N) +
                  2 * C / Real.log (N : ℝ)) +
            (((2 ^ (2 * (E / 2 + 1)) : ℕ) : ℝ) ^ delta *
              (C * Real.log 2 +
                2 * C /
                  Real.log ((2 ^ (E / 2 + 1) : ℕ) : ℝ))))) := by
  exact card_smoothNumbersUpTo_le_rankinChebyshevHalfPower_of_le
    hdelta hdeltaOne z (2 ^ E + 1) (two_pow_cutoff_succ_le_halfPower E)
      (by omega) hC hP hN hNE




theorem exists_unconditional_smoothRankinHalfPower_cardinalityBound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ {delta : ℝ} (z y : ℕ) {m : ℕ},
        0 ≤ delta → delta < 1 → y ≤ 2 ^ (2 * m) → 0 < m → N ≤ 2 ^ m →
        ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
          (z : ℝ) ^ (1 - delta) *
            Real.exp ((1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
              (((2 ^ m : ℕ) : ℝ) ^ delta *
                  (primeReciprocalPrefix N +
                    C * (logLogNat (2 ^ m) - logLogNat N) +
                      2 * C / Real.log (N : ℝ)) +
                (((2 ^ (2 * m) : ℕ) : ℝ) ^ delta *
                  (C * Real.log 2 +
                    2 * C / Real.log ((2 ^ m : ℕ) : ℝ))))) := by
  obtain ⟨C, hC, N, hN, hP⟩ := exists_primeCountingUpperBound
  refine ⟨C, hC, N, hN, ?_⟩
  intro delta z y m hdelta hdeltaOne hym hm hNm
  exact card_smoothNumbersUpTo_le_rankinChebyshevHalfPower_of_le
    hdelta hdeltaOne z y hym hm hC.le hP hN hNm

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/QuadraticVariationReduction.lean.
section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos
namespace Problem520
























noncomputable def caichBlockEnergyMax
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (ell : ℕ) (omega : Omega) : ℝ :=
  (Finset.range (J ell + 1)).sup' Finset.nonempty_range_add_one
    (fun j => U ell j omega)



def qvSmoothingGoodAtScale
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (E : ℕ → ℕ → Omega → ℝ) (D : ℝ)
    (ell : ℕ) (omega : Omega) : Prop :=
  ∀ r ∈ tests ell,
    largestPrimeQuadraticVariation omega
        (x ell r) (a ell r) (b ell r) / (x ell r : ℝ) ≤
      D * ((ell : ℝ) * Real.log (ell : ℝ) *
        caichBlockEnergyMax J U ell omega + E ell r omega)


def blockEnergyMaxGoodAtScale
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (B : ℝ) (K ell : ℕ) (omega : Omega) : Prop :=
  caichBlockEnergyMax J U ell omega ≤
    B * Real.sqrt
      ((ell : ℝ) ^ 10 /
        ((ell : ℝ) * Real.log (ell : ℝ))) /
      (ell : ℝ) ^ ((K : ℝ) / 2)


def auxiliaryRemainderGoodAtScale
    (tests : ℕ → Finset ℕ) (E : ℕ → ℕ → Omega → ℝ)
    (B : ℝ) (K ell : ℕ) (omega : Omega) : Prop :=
  ∀ r ∈ tests ell,
    E ell r omega ≤
      B * (ell : ℝ) ^ 10 / (ell : ℝ) ^ ((K : ℝ) / 2)



noncomputable def caichQuadraticVariationThreshold
    (C : ℝ) (K : ℕ) (x : ℕ → ℕ → ℕ)
    (ell r : ℕ) : ℝ :=
  C * (x ell r : ℝ) * (ell : ℝ) ^ 10 /
    (ell : ℝ) ^ ((K : ℝ) / 2)



def testPointQuadraticVariationGoodAtScale
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (C : ℝ) (K ell : ℕ) (omega : Omega) : Prop :=
  ∀ r ∈ tests ell,
    largestPrimeQuadraticVariation omega
        (x ell r) (a ell r) (b ell r) ≤
      caichQuadraticVariationThreshold C K x ell r

def qvSmoothingGoodEvent
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (E : ℕ → ℕ → Omega → ℝ) (D : ℝ) (ell : ℕ) : Set Omega :=
  {omega | qvSmoothingGoodAtScale tests x a b J U E D ell omega}

def blockEnergyMaxGoodEvent
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (B : ℝ) (K ell : ℕ) : Set Omega :=
  {omega | blockEnergyMaxGoodAtScale J U B K ell omega}

def auxiliaryRemainderGoodEvent
    (tests : ℕ → Finset ℕ) (E : ℕ → ℕ → Omega → ℝ)
    (B : ℝ) (K ell : ℕ) : Set Omega :=
  {omega | auxiliaryRemainderGoodAtScale tests E B K ell omega}

def testPointQuadraticVariationGoodEvent
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (C : ℝ) (K ell : ℕ) : Set Omega :=
  {omega | testPointQuadraticVariationGoodAtScale tests x a b C K ell omega}

def qvSmoothingFailure
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (E : ℕ → ℕ → Omega → ℝ) (D : ℝ) (ell : ℕ) : Set Omega :=
  (qvSmoothingGoodEvent tests x a b J U E D ell)ᶜ

def blockEnergyMaxFailure
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (B : ℝ) (K ell : ℕ) : Set Omega :=
  (blockEnergyMaxGoodEvent J U B K ell)ᶜ



def auxiliaryRemainderFailure
    (tests : ℕ → Finset ℕ) (E : ℕ → ℕ → Omega → ℝ)
    (B : ℝ) (K ell : ℕ) : Set Omega :=
  (auxiliaryRemainderGoodEvent tests E B K ell)ᶜ



def quadraticVariationReductionFailure
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (J : ℕ → ℕ) (U : ℕ → ℕ → Omega → ℝ)
    (E : ℕ → ℕ → Omega → ℝ) (D B : ℝ) (K ell : ℕ) :
    Set Omega :=
  qvSmoothingFailure tests x a b J U E D ell ∪
    blockEnergyMaxFailure J U B K ell ∪
    auxiliaryRemainderFailure tests E B K ell













end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichConcentration.lean.
section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Erdos
namespace Problem520















end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnvelope.lean.
section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff BigOperators

namespace Erdos.Problem1144









theorem candidate_measurableCylinders_measureDense
    (ν : Measure Omega) [IsFiniteMeasure ν] :
    ν.MeasureDense (measurableCylinders (fun _ : ℕ => Bool)) := by
  apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν
  · exact ⟨empty_mem_measurableCylinders _,
      fun _ h => compl_mem_measurableCylinders h,
      fun _ _ hs ht => union_mem_measurableCylinders hs ht⟩
  · exact generateFrom_measurableCylinders.symm




theorem exists_candidate_measurableCylinder_concentration
    (ν : Measure Omega) [IsFiniteMeasure ν] {E : Set Omega}
    (hE : MeasurableSet E) (hpos : 0 < ν.real E)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ C ∈ measurableCylinders (fun _ : ℕ => Bool),
      0 < ν.real C ∧ (1 - δ) * ν.real C < ν.real (C ∩ E) := by
  have heps : 0 < δ * ν.real E / 2 := by positivity
  obtain ⟨C, hC, herr⟩ := (candidate_measurableCylinders_measureDense ν).approx
    E hE (measure_ne_top _ _) (δ * ν.real E / 2) heps
  have herrR : ν.real (E ∆ C) < δ * ν.real E / 2 := by
    exact (ENNReal.toReal_lt_of_lt_ofReal herr)
  have hEC : ν.real E - ν.real C ≤ ν.real (E ∆ C) :=
    (le_measureReal_diff (μ := ν) (s₁ := E) (s₂ := C)).trans
      (measureReal_mono (by intro x hx; exact Or.inl hx))
  have hCE : ν.real (C \ E) ≤ ν.real (E ∆ C) :=
    measureReal_mono (by intro x hx; exact Or.inr hx)
  have hChalf : ν.real E / 2 < ν.real C := by nlinarith
  have hClarge : 0 < ν.real C := by linarith
  have hdiff : ν.real (C \ E) < δ * ν.real C := by nlinarith
  have hsplit := measureReal_inter_add_diff (μ := ν) (s := C) hE
  exact ⟨C, hC, hClarge, by nlinarith⟩


def candidateCylinder (s : Finset ℕ) (η : s → Bool) : Set Omega :=
  cylinder s {η}

theorem measurableSet_candidateCylinder (s : Finset ℕ) (η : s → Bool) :
    MeasurableSet (candidateCylinder s η) :=
  (measurableSet_singleton η).cylinder s

theorem mu_candidateCylinder (s : Finset ℕ) (η : s → Bool) :
    mu (candidateCylinder s η) = (1 / 2 : ℝ≥0∞) ^ s.card := by
  classical
  unfold candidateCylinder mu
  rw [Measure.infinitePi_cylinder _ (measurableSet_singleton η), Measure.pi_singleton]
  have hcoin : ∀ b : Bool, coin {b} = (1 / 2 : ℝ≥0∞) := by
    intro b
    cases b <;> simp [coin]
  simp [hcoin]

theorem mu_candidateCylinder_ne_zero (s : Finset ℕ) (η : s → Bool) :
    mu (candidateCylinder s η) ≠ 0 := by
  rw [mu_candidateCylinder]
  exact pow_ne_zero _ (by norm_num)

noncomputable def candidateCylinderLaw (s : Finset ℕ) (η : s → Bool) : Measure Omega :=
  ProbabilityTheory.cond mu (candidateCylinder s η)

instance candidateCylinderLaw_isProbabilityMeasure (s : Finset ℕ) (η : s → Bool) :
    IsProbabilityMeasure (candidateCylinderLaw s η) :=
  ProbabilityTheory.cond_isProbabilityMeasure (mu_candidateCylinder_ne_zero s η)

theorem candidateCylinderLaw_real (s : Finset ℕ) (η : s → Bool) (E : Set Omega) :
    (candidateCylinderLaw s η).real E =
      mu.real (candidateCylinder s η ∩ E) / mu.real (candidateCylinder s η) := by
  simp only [measureReal_def]
  unfold candidateCylinderLaw
  rw [ProbabilityTheory.cond_apply (measurableSet_candidateCylinder s η),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring



theorem exists_candidateCylinder_concentration
    (ν : Measure Omega) [IsFiniteMeasure ν] {E : Set Omega}
    (hE : MeasurableSet E) (hpos : 0 < ν.real E)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ (s : Finset ℕ) (η : s → Bool), 0 < ν.real (candidateCylinder s η) ∧
      (1 - δ) * ν.real (candidateCylinder s η) <
        ν.real (candidateCylinder s η ∩ E) := by
  classical
  obtain ⟨C, hC, _, hconc⟩ :=
    exists_candidate_measurableCylinder_concentration ν hE hpos hδ hδone
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders C).mp hC
  have hCmeas : MeasurableSet (cylinder s B : Set Omega) :=
    MeasurableSet.of_mem_measurableCylinders hC
  have hsum (ξ : Measure Omega) [IsFiniteMeasure ξ] :
      (∑ η ∈ B.toFinset, ξ.real (candidateCylinder s η)) =
        ξ.real (cylinder s B) := by
    simpa only [candidateCylinder, cylinder, Set.coe_toFinset] using
      (sum_measureReal_preimage_singleton (μ := ξ) B.toFinset
        (f := s.restrict) (fun η _ => measurableSet_candidateCylinder s η))
  have hsumE : (∑ η ∈ B.toFinset, ν.real (candidateCylinder s η ∩ E)) =
      ν.real (cylinder s B ∩ E) := by
    have h := hsum (ν.restrict E)
    simpa only [measureReal_restrict_apply (measurableSet_candidateCylinder s _),
      measureReal_restrict_apply hCmeas] using h
  obtain ⟨η, hη⟩ : ∃ η : s → Bool,
      (1 - δ) * ν.real (candidateCylinder s η) <
        ν.real (candidateCylinder s η ∩ E) := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := B.toFinset) (fun η _ => hn η)
    rw [← Finset.mul_sum] at h
    rw [hsumE, hsum ν] at h
    linarith
  refine ⟨s, η, ?_, hη⟩
  have hmono : ν.real (candidateCylinder s η ∩ E) ≤
      ν.real (candidateCylinder s η) := measureReal_mono inter_subset_left
  have hnonneg := measureReal_nonneg (μ := ν) (s := candidateCylinder s η)
  by_contra! hn
  have hz : ν.real (candidateCylinder s η) = 0 := le_antisymm hn hnonneg
  simp only [hz, mul_zero] at hη hmono
  linarith


def candidateUpperEnvelope (M : ℝ) : Set Omega :=
  {omega | ∀ N : ℕ, normSum omega N ≤ M}

theorem measurableSet_candidateUpperEnvelope (M : ℝ) :
    MeasurableSet (candidateUpperEnvelope M) := by
  simpa only [candidateUpperEnvelope, setOf_forall] using
    (MeasurableSet.iInter fun N =>
      measurableSet_le (measurable_normSum N) (measurable_const (a := M)))



theorem candidate_positive_frequently_of_no_upperEnvelope (omega : Omega)
    (h : ∀ M : ℕ, omega ∉ candidateUpperEnvelope (M : ℝ)) :
    ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ normSum omega N := by
  intro A
  rw [frequently_atTop]
  intro N₀
  obtain ⟨M, hM⟩ := exists_nat_gt (max A (Real.sqrt (N₀ + 1 : ℕ)))
  have hnot := h M
  simp only [candidateUpperEnvelope, mem_setOf_eq, not_forall, not_le] at hnot
  obtain ⟨N, hN⟩ := hnot
  refine ⟨N, ?_, (le_max_left _ _).trans (hM.le.trans hN.le)⟩
  by_contra! hsmall
  have hbound := (le_abs_self (normSum omega N)).trans (abs_normSum_le_sqrt omega N)
  have hsqrt : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt ((N₀ + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hsmall.le)
  have := le_max_right A (Real.sqrt (N₀ + 1 : ℕ))
  linarith



theorem candidate_upperEnvelope_null_of_cylinder_gap
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1)
    (hgap : ∀ (s : Finset ℕ) (η : s → Bool),
      mu.real (candidateCylinder s η ∩ candidateUpperEnvelope M) ≤
        (1 - δ) * mu.real (candidateCylinder s η)) :
    mu (candidateUpperEnvelope M) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hpos
  obtain ⟨s, η, _, hconc⟩ := exists_candidateCylinder_concentration mu
    (measurableSet_candidateUpperEnvelope M) hpos hδ hδone
  exact (not_lt_of_ge (hgap s η)) hconc




theorem erdos1144_of_candidateCylinderEnvelopeGap
    (hgap : ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (s : Finset ℕ) (η : s → Bool),
        mu.real (candidateCylinder s η ∩ candidateUpperEnvelope M) ≤
          (1 - δ) * mu.real (candidateCylinder s η)) : Erdos1144 := by
  have hnull : ∀ M : ℕ, mu (candidateUpperEnvelope M) = 0 := by
    intro M
    obtain ⟨δ, hδ, hδone, hbound⟩ := hgap M
    exact candidate_upperEnvelope_null_of_cylinder_gap M hδ hδone hbound
  have hae : ∀ᵐ omega ∂mu, ∀ M : ℕ, omega ∉ candidateUpperEnvelope M :=
    ae_all_iff.mpr (fun M => by simpa only [ae_iff, not_not, setOf_mem_eq] using hnull M)
  exact hae.mono fun omega h => candidate_positive_frequently_of_no_upperEnvelope omega h


theorem erdos1144_of_candidateConditionalEnvelopeGap
    (hgap : ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (s : Finset ℕ) (η : s → Bool),
        (candidateCylinderLaw s η).real (candidateUpperEnvelope M) ≤ 1 - δ) :
    Erdos1144 := by
  apply erdos1144_of_candidateCylinderEnvelopeGap
  intro M
  obtain ⟨δ, hδ, hδone, hbound⟩ := hgap M
  refine ⟨δ, hδ, hδone, fun s η => ?_⟩
  have h := hbound s η
  rw [candidateCylinderLaw_real] at h
  have hpos : 0 < mu.real (candidateCylinder s η) :=
    ENNReal.toReal_pos (mu_candidateCylinder_ne_zero s η) (measure_ne_top _ _)
  exact (div_le_iff₀ hpos).mp h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/PositiveBlockCertificate.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144


def blockSuccess (X Y : ℕ → ℕ) (M : ℕ → ℝ) (omega : Omega) (j : ℕ) : Prop :=
  ∃ N ∈ Finset.Icc (X j) (Y j), M j ≤ normSum omega N


def blockFailure (X Y : ℕ → ℕ) (M : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ blockSuccess X Y M omega j}







structure PositiveBlockOmega where
  X : ℕ → ℕ
  Y : ℕ → ℕ
  M : ℕ → ℝ
  fail : ℕ → ℝ≥0∞
  X_tendsto : Tendsto X atTop atTop
  M_tendsto : Tendsto M atTop atTop
  fail_summable : (∑' j, fail j) ≠ ⊤
  prob_fail :
    ∀ j, mu (blockFailure X Y M j) ≤ fail j









structure ConditionalPositiveBlockOmega where
  X : ℕ → ℕ
  Y : ℕ → ℕ
  M : ℕ → ℝ
  ℱ : Filtration ℕ (inferInstance : MeasurableSpace Omega)
  lower : ℝ
  lower_pos : 0 < lower
  X_tendsto : Tendsto X atTop atTop
  M_tendsto : Tendsto M atTop atTop
  success_measurable :
    ∀ j, MeasurableSet[ℱ j]
      {omega : Omega | blockSuccess X Y M omega j}
  condExp_success_lower :
    ∀ j, ∀ᵐ omega ∂mu,
      lower ≤
        (mu[({omega : Omega | blockSuccess X Y M omega (j + 1)}).indicator
          (1 : Omega → ℝ) | ℱ j]) omega


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/Multiplicativity.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem1144








theorem sfKernel_prime_mul_of_not_dvd
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    sfKernel (p * m) = insert p (sfKernel m) := by
  ext q
  by_cases hq : q = p
  · subst q
    have hodd : Odd ((p * m).factorization p) := by
      rw [Nat.factorization_mul hp.ne_zero hm.ne']
      simp [hp.factorization, Nat.factorization_eq_zero_of_not_dvd hpm]
    rw [Finset.mem_insert, mem_sfKernel_iff_odd_factorization]
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact hodd
  · have hfac : (p * m).factorization q = m.factorization q := by
      rw [Nat.factorization_mul hp.ne_zero hm.ne', hp.factorization]
      simp [hq]
    rw [Finset.mem_insert, mem_sfKernel_iff_odd_factorization,
      mem_sfKernel_iff_odd_factorization, hfac]
    simp [hq]



theorem not_mem_sfKernel_of_not_dvd
    {p m : ℕ} (hpm : ¬ p ∣ m) :
    p ∉ sfKernel m := by
  intro hp_mem
  have hodd : Odd (m.factorization p) :=
    (mem_sfKernel_iff_odd_factorization m p).mp hp_mem
  have hzero : m.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hpm
  rw [hzero] at hodd
  exact Nat.not_odd_zero hodd






theorem f_prime_mul_of_not_dvd
    (omega : Omega) {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    f omega (p * m) = eps omega p * f omega m := by
  have hnotmem : p ∉ sfKernel m := not_mem_sfKernel_of_not_dvd hpm
  rw [f, sfKernel_prime_mul_of_not_dvd hp hm hpm]
  rw [Finset.prod_insert hnotmem]
  rfl




theorem sfKernel_prime_mul
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    sfKernel (p * m) =
      if p ∈ sfKernel m then (sfKernel m).erase p
      else insert p (sfKernel m) := by
  classical
  by_cases hpmem : p ∈ sfKernel m
  · rw [if_pos hpmem]
    have hpodd : Odd (m.factorization p) :=
      (mem_sfKernel_iff_odd_factorization m p).mp hpmem
    ext q
    have hfac :
        (p * m).factorization q = p.factorization q + m.factorization q := by
      simpa [Finsupp.add_apply] using congrFun
        (congrArg DFunLike.coe
          (Nat.factorization_mul hp.ne_zero hm.ne')) q
    rw [Finset.mem_erase, mem_sfKernel_iff_odd_factorization,
      mem_sfKernel_iff_odd_factorization, hfac, hp.factorization]
    by_cases hqp : q = p
    · subst q
      simp [hpodd]
    · simp [hqp]
  · rw [if_neg hpmem]
    have hpnotodd : ¬ Odd (m.factorization p) := by
      simpa [mem_sfKernel_iff_odd_factorization] using hpmem
    ext q
    have hfac :
        (p * m).factorization q = p.factorization q + m.factorization q := by
      simpa [Finsupp.add_apply] using congrFun
        (congrArg DFunLike.coe
          (Nat.factorization_mul hp.ne_zero hm.ne')) q
    rw [Finset.mem_insert, mem_sfKernel_iff_odd_factorization,
      mem_sfKernel_iff_odd_factorization, hfac, hp.factorization]
    by_cases hqp : q = p
    · subst q
      have heven : Even (m.factorization p) :=
        Nat.not_odd_iff_even.mp hpnotodd
      have hodd : Odd (1 + m.factorization p) := by
        simpa [add_comm] using heven.add_one
      simp [hodd]
    · simp [hqp]



theorem f_prime_mul
    (omega : Omega) {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    f omega (p * m) = eps omega p * f omega m := by
  classical
  rw [f, sfKernel_prime_mul hp hm]
  by_cases hpmem : p ∈ sfKernel m
  · rw [if_pos hpmem]
    change (∏ q ∈ (sfKernel m).erase p, eps omega q) =
      eps omega p * ∏ q ∈ sfKernel m, eps omega q
    rw [← Finset.mul_prod_erase (sfKernel m) (eps omega) hpmem]
    rw [← mul_assoc, eps_mul_self, one_mul]
  · rw [if_neg hpmem, Finset.prod_insert hpmem]
    rfl





theorem f_mul_of_pos
    (omega : Omega) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    f omega (m * n) = f omega m * f omega n := by
  let motive : ℕ → Prop := fun a ↦
    a = 0 ∨ ∀ b : ℕ, 0 < b → f omega (a * b) = f omega a * f omega b
  have hall : ∀ a : ℕ, motive a := by
    apply induction_on_primes
    · exact Or.inl rfl
    · exact Or.inr (by intro b hb; simp)
    · intro p a hp ih
      by_cases ha : a = 0
      · exact Or.inl (by simp [ha])
      · have haPos : 0 < a := Nat.pos_of_ne_zero ha
        have ihMul : ∀ b : ℕ, 0 < b →
            f omega (a * b) = f omega a * f omega b :=
          ih.resolve_left ha
        refine Or.inr ?_
        intro b hb
        calc
          f omega ((p * a) * b) = f omega (p * (a * b)) := by
            rw [mul_assoc]
          _ = eps omega p * f omega (a * b) :=
            f_prime_mul omega hp (Nat.mul_pos haPos hb)
          _ = eps omega p * (f omega a * f omega b) := by
            rw [ihMul b hb]
          _ = (eps omega p * f omega a) * f omega b := by ring
          _ = f omega (p * a) * f omega b := by
            rw [f_prime_mul omega hp haPos]
  exact (hall m).resolve_left hm.ne' n hn

theorem f_mul_of_ne_zero
    (omega : Omega) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    f omega (m * n) = f omega m * f omega n :=
  f_mul_of_pos omega (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)




noncomputable def fMonoidWithZeroHom (omega : Omega) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else f omega n
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [hm, hn, mul_eq_zero, or_false, if_false]
    exact f_mul_of_ne_zero omega hm hn

@[simp] theorem fMonoidWithZeroHom_apply_of_pos
    (omega : Omega) {n : ℕ} (hn : 0 < n) :
    fMonoidWithZeroHom omega n = f omega n := by
  simp [fMonoidWithZeroHom, hn.ne']

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/RademacherConcentration.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem1144










theorem integral_eps (p : ℕ) :
    ∫ omega, eps omega p ∂mu = 0 := by
  have hmap : mu.map (fun omega : Omega => omega p) = coin := map_eval_mu p
  calc
    ∫ omega, eps omega p ∂mu = ∫ omega, boolSign (omega p) ∂mu := by rfl
    _ = ∫ b, boolSign b ∂(mu.map fun omega : Omega => omega p) := by
      exact (integral_map (μ := mu) (φ := fun omega : Omega => omega p)
        (measurable_pi_apply p).aemeasurable
        ((measurable_of_finite boolSign).aestronglyMeasurable)).symm
    _ = ∫ b, boolSign b ∂coin := by rw [hmap]
    _ = 0 := integral_boolSign


theorem hasSubgaussianMGF_eps (p : ℕ) :
    HasSubgaussianMGF (fun omega : Omega => eps omega p) (1 : NNReal) mu := by
  have hb : ∀ᵐ omega ∂mu, eps omega p ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun omega => by
      unfold eps
      by_cases h : omega p <;> simp [h]
  convert
    (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := mu) (X := fun omega : Omega => eps omega p) (a := -1) (b := 1)
      (measurable_eps p).aemeasurable hb (integral_eps p)) using 1
  norm_num


theorem iIndepFun_eps :
    iIndepFun (fun p (omega : Omega) => eps omega p) mu := by
  simpa [Function.comp_def, eps_eq_boolSign] using
    (iIndepFun_coordinates.comp
      (fun _p => boolSign)
      (fun _p => measurable_of_finite boolSign))



theorem hasSubgaussianMGF_weighted_eps (a : ℕ → ℝ) (p : ℕ) :
    HasSubgaussianMGF (fun omega : Omega => -(a p) * eps omega p)
      (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal) mu := by
  let c : NNReal := ⟨(-(a p)) ^ 2, sq_nonneg (-(a p))⟩
  have h : HasSubgaussianMGF (fun omega : Omega => -(a p) * eps omega p) (c * 1) mu :=
    (hasSubgaussianMGF_eps p).const_mul (-(a p))
  have hv : c * 1 = (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal) := by
    apply Subtype.ext
    change (-(a p)) ^ 2 * 1 = (a p) ^ 2
    ring
  exact hv ▸ h

@[simp] theorem abs_eps (omega : Omega) (p : ℕ) :
    |eps omega p| = 1 := by
  unfold eps
  by_cases h : omega p <;> simp [h]


noncomputable def epsLinearForm (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) : ℝ :=
  ∑ p ∈ s, a p * eps omega p


def freshSignFlip (s : Finset ℕ) (omega : Omega) : Omega :=
  fun p => if p ∈ s then !omega p else omega p


theorem measurable_freshSignFlip (s : Finset ℕ) :
    Measurable (freshSignFlip s) := by
  let flipCoord : (p : ℕ) → Bool → Bool := fun p b => if p ∈ s then !b else b
  change Measurable (fun omega : Omega => fun p => flipCoord p (omega p))
  exact Measurable.of_eval fun p =>
    (measurable_of_finite (flipCoord p)).comp (measurable_pi_apply p)


theorem coin_map_not : coin.map (fun b : Bool => !b) = coin := by
  ext t ht
  by_cases hf : false ∈ t <;> by_cases htmem : true ∈ t <;>
    simp [Measure.map_apply (measurable_of_finite fun b : Bool => !b) ht, coin, hf, htmem]



theorem measurePreserving_freshSignFlip (s : Finset ℕ) :
    MeasurePreserving (freshSignFlip s) mu mu := by
  let flipCoord : (p : ℕ) → Bool → Bool := fun p b => if p ∈ s then !b else b
  refine ⟨measurable_freshSignFlip s, ?_⟩
  change Measure.map (fun omega : Omega => fun p => flipCoord p (omega p))
      (Measure.infinitePi fun _ : ℕ => coin) = Measure.infinitePi fun _ : ℕ => coin
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => coin)
    (fun p => measurable_of_finite (flipCoord p))]
  congr 1
  funext p
  dsimp [flipCoord]
  by_cases hp : p ∈ s
  · simp [hp, coin_map_not]
  · simp [hp]

@[simp] theorem eps_freshSignFlip_of_mem
    (s : Finset ℕ) (omega : Omega) {p : ℕ} (hp : p ∈ s) :
    eps (freshSignFlip s omega) p = -eps omega p := by
  unfold freshSignFlip eps
  simp [hp]
  cases omega p <;> simp

@[simp] theorem eps_freshSignFlip_of_notMem
    (s : Finset ℕ) (omega : Omega) {p : ℕ} (hp : p ∉ s) :
    eps (freshSignFlip s omega) p = eps omega p := by
  simp [freshSignFlip, eps, hp]



theorem epsLinearForm_freshSignFlip
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) :
    epsLinearForm s a (freshSignFlip s omega) = -epsLinearForm s a omega := by
  unfold epsLinearForm
  calc
    ∑ p ∈ s, a p * eps (freshSignFlip s omega) p =
        ∑ p ∈ s, -(a p * eps omega p) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      rw [eps_freshSignFlip_of_mem s omega hp]
      ring
    _ = -∑ p ∈ s, a p * eps omega p := by
      rw [Finset.sum_neg_distrib]


theorem measurable_epsLinearForm (s : Finset ℕ) (a : ℕ → ℝ) :
    Measurable fun omega : Omega => epsLinearForm s a omega := by
  unfold epsLinearForm
  exact Finset.measurable_sum _ fun p _ => (measurable_eps p).const_mul (a p)



theorem abs_epsLinearForm_le (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) :
    |epsLinearForm s a omega| ≤ ∑ p ∈ s, |a p| := by
  unfold epsLinearForm
  calc
    |∑ p ∈ s, a p * eps omega p|
        ≤ ∑ p ∈ s, |a p * eps omega p| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ s, |a p| := by
          refine Finset.sum_congr rfl ?_
          intro p _hp
          simp [abs_mul]




theorem integrable_epsLinearForm_pow
    (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    Integrable (fun omega : Omega => (epsLinearForm s a omega) ^ k) mu := by
  let C : ℝ := ∑ p ∈ s, |a p|
  have hmeas :
      AEStronglyMeasurable
        (fun omega : Omega => (epsLinearForm s a omega) ^ k) mu :=
    ((measurable_epsLinearForm s a).pow_const k).aestronglyMeasurable
  refine Integrable.of_bound hmeas (C ^ k) ?_
  exact ae_of_all _ fun omega => by
    have hC : 0 ≤ C := by
      exact Finset.sum_nonneg fun p _hp => abs_nonneg (a p)
    have hbound : |epsLinearForm s a omega| ^ k ≤ C ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_epsLinearForm_le s a omega) k
    simpa [Real.norm_eq_abs, abs_pow, C] using hbound


theorem integrable_epsLinearForm_sq (s : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (fun omega : Omega => (epsLinearForm s a omega) ^ 2) mu :=
  integrable_epsLinearForm_pow s a 2


theorem integrable_epsLinearForm_fourth (s : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (fun omega : Omega => (epsLinearForm s a omega) ^ 4) mu :=
  integrable_epsLinearForm_pow s a 4


theorem integrable_eps_mul_eps (p q : ℕ) :
    Integrable (fun omega : Omega => eps omega p * eps omega q) mu := by
  refine
    Integrable.of_bound
      ((measurable_eps p).mul (measurable_eps q)).aestronglyMeasurable
      1 ?_
  exact ae_of_all _ fun omega => by
    simp [Real.norm_eq_abs]


theorem integral_eps_mul_eps (p q : ℕ) :
    ∫ omega, eps omega p * eps omega q ∂mu =
      if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst q
    simp [eps_mul_self]
  · let P : Finset ℕ := {p, q}
    let k : ℕ → ℕ := fun r => if r = p then 1 else if r = q then 1 else 0
    have hfun :
        (fun omega : Omega => eps omega p * eps omega q) =
      fun omega : Omega => coordChar P k omega := by
      funext omega
      simp [P, k, coordChar, hpq]
    rw [hfun]
    have hzero :
        ∫ omega, coordChar P k omega ∂mu = 0 := by
      refine integral_coordChar_of_exists_odd P k ?_
      exact ⟨p, by simp [P], by simp [k]⟩
    simpa [hpq] using hzero


theorem integral_weighted_eps (a : ℕ → ℝ) (p : ℕ) :
    ∫ omega, a p * eps omega p ∂mu = 0 := by
  simp [integral_const_mul, integral_eps]



theorem integral_weighted_eps_sq (a : ℕ → ℝ) (p : ℕ) :
    ∫ omega, (a p * eps omega p) ^ 2 ∂mu = a p ^ 2 := by
  calc
    ∫ omega, (a p * eps omega p) ^ 2 ∂mu = ∫ omega, (a p ^ 2 : ℝ) ∂mu := by
      congr 1
      funext omega
      simp [pow_two, mul_comm, mul_left_comm]
    _ = a p ^ 2 := by simp


theorem integral_weighted_eps_cube (a : ℕ → ℝ) (p : ℕ) :
    ∫ omega, (a p * eps omega p) ^ 3 ∂mu = 0 := by
  calc
    ∫ omega, (a p * eps omega p) ^ 3 ∂mu =
        ∫ omega, (a p ^ 3) * eps omega p ∂mu := by
      congr 1
      funext omega
      simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]
    _ = 0 := by simp [integral_const_mul, integral_eps]



theorem integral_weighted_eps_fourth (a : ℕ → ℝ) (p : ℕ) :
    ∫ omega, (a p * eps omega p) ^ 4 ∂mu = a p ^ 4 := by
  calc
    ∫ omega, (a p * eps omega p) ^ 4 ∂mu = ∫ omega, (a p ^ 4 : ℝ) ∂mu := by
      congr 1
      funext omega
      simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]
    _ = a p ^ 4 := by simp


theorem integral_epsLinearForm_sq_eq_sum_sq
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ omega, (epsLinearForm s a omega) ^ 2 ∂mu =
      ∑ p ∈ s, a p ^ 2 := by
  classical
  unfold epsLinearForm
  rw [show
      (fun omega : Omega => (∑ p ∈ s, a p * eps omega p) ^ 2) =
        fun omega : Omega =>
          (∑ p ∈ s, a p * eps omega p) *
            (∑ p ∈ s, a p * eps omega p) by
        funext omega
        rw [pow_two]]
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro p hp
    rw [integral_finsetSum]
    · calc
        ∑ q ∈ s, ∫ omega, (a p * eps omega p) * (a q * eps omega q) ∂mu
            =
          ∑ q ∈ s, if q = p then a p ^ 2 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            calc
              ∫ omega, (a p * eps omega p) * (a q * eps omega q) ∂mu
                  =
                a p * a q * ∫ omega, eps omega p * eps omega q ∂mu := by
                  rw [← integral_const_mul]
                  congr 1
                  funext omega
                  ring
              _ = if q = p then a p ^ 2 else 0 := by
                  by_cases hqp : q = p
                  · subst q
                    simp [eps_mul_self, pow_two]
                  · have hpq : p ≠ q := by
                      intro hpq
                      exact hqp hpq.symm
                    simp [integral_eps_mul_eps, hpq, hqp]
        _ = a p ^ 2 := by
            rw [Finset.sum_ite_eq' s p (fun _ => a p ^ 2), if_pos hp]
    · intro q _hq
      have hint :
          Integrable
            (fun omega : Omega => (a p * a q) * (eps omega p * eps omega q)) mu :=
        (integrable_eps_mul_eps p q).const_mul (a p * a q)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hint
  · intro p _hp
    exact
      integrable_finsetSum s fun q _hq => by
        have hint :
            Integrable
              (fun omega : Omega => (a p * a q) * (eps omega p * eps omega q)) mu :=
          (integrable_eps_mul_eps p q).const_mul (a p * a q)
        simpa [mul_comm, mul_left_comm, mul_assoc] using hint



theorem indepFun_weighted_eps_epsLinearForm_of_notMem
    (s : Finset ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ∉ s) :
    (fun omega : Omega => a i * eps omega i) ⟂ᵢ[mu]
      (fun omega : Omega => epsLinearForm s a omega) := by
  have hindep : iIndepFun (fun p (omega : Omega) => a p * eps omega p) mu := by
    simpa [Function.comp_def] using
      (iIndepFun_eps.comp
        (fun p x => a p * x)
        (fun p => measurable_const_mul (a p)))
  have hmeas : ∀ p, Measurable (fun omega : Omega => a p * eps omega p) := by
    intro p
    exact (measurable_eps p).const_mul (a p)
  have h := hindep.indepFun_finsetSum_of_notMem hmeas hi
  convert h.symm using 1
  ext omega
  simp [epsLinearForm]



theorem integral_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem
    (s : Finset ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ∉ s) (m n : ℕ) :
    ∫ omega, (a i * eps omega i) ^ m * (epsLinearForm s a omega) ^ n ∂mu =
      (∫ omega, (a i * eps omega i) ^ m ∂mu) *
        (∫ omega, (epsLinearForm s a omega) ^ n ∂mu) := by
  have hpow :=
    (indepFun_weighted_eps_epsLinearForm_of_notMem s a hi).comp
      (measurable_id.pow_const m) (measurable_id.pow_const n)
  simpa [Function.comp_def] using hpow.integral_fun_mul_eq_mul_integral
    (((measurable_eps i).const_mul (a i)).pow_const m).aestronglyMeasurable
    ((measurable_epsLinearForm s a).pow_const n).aestronglyMeasurable


theorem integrable_weighted_eps_pow (a : ℕ → ℝ) (i k : ℕ) :
    Integrable (fun omega : Omega => (a i * eps omega i) ^ k) mu := by
  simpa [epsLinearForm] using (integrable_epsLinearForm_pow ({i} : Finset ℕ) a k)



theorem integrable_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem
    (s : Finset ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ∉ s) (m n : ℕ) :
    Integrable
      (fun omega : Omega => (a i * eps omega i) ^ m * (epsLinearForm s a omega) ^ n)
      mu := by
  have hpow :
      (fun omega : Omega => (a i * eps omega i) ^ m) ⟂ᵢ[mu]
        (fun omega : Omega => (epsLinearForm s a omega) ^ n) :=
    (indepFun_weighted_eps_epsLinearForm_of_notMem s a hi).comp
      (measurable_id.pow_const m) (measurable_id.pow_const n)
  exact hpow.integrable_mul (integrable_weighted_eps_pow a i m)
    (integrable_epsLinearForm_pow s a n)



theorem integral_epsLinearForm_insert_fourth
    (s : Finset ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ∉ s) :
    ∫ omega, (epsLinearForm (insert i s) a omega) ^ 4 ∂mu =
      a i ^ 4 + 6 * a i ^ 2 * (∑ p ∈ s, a p ^ 2) +
        ∫ omega, (epsLinearForm s a omega) ^ 4 ∂mu := by
  let X : Omega → ℝ := fun omega => a i * eps omega i
  let L : Omega → ℝ := fun omega => epsLinearForm s a omega
  have hinsert : ∀ omega, epsLinearForm (insert i s) a omega = X omega + L omega := by
    intro omega
    simp [X, L, epsLinearForm, Finset.sum_insert, hi]
  have hexpand :
      (fun omega : Omega => (epsLinearForm (insert i s) a omega) ^ 4) =
        fun omega : Omega =>
          X omega ^ 4 + (4 * (X omega ^ 3 * L omega) +
            (6 * (X omega ^ 2 * L omega ^ 2) +
              (4 * (X omega * L omega ^ 3) + L omega ^ 4))) := by
    funext omega
    rw [hinsert omega]
    ring
  rw [hexpand]
  have hX4 : ∫ omega, X omega ^ 4 ∂mu = a i ^ 4 := by
    simpa [X] using integral_weighted_eps_fourth a i
  have hX3L : ∫ omega, X omega ^ 3 * L omega ∂mu = 0 := by
    have h := integral_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem s a hi 3 1
    simpa [X, L, integral_weighted_eps_cube] using h
  have hX2L2 :
      ∫ omega, X omega ^ 2 * L omega ^ 2 ∂mu =
        a i ^ 2 * (∑ p ∈ s, a p ^ 2) := by
    have h := integral_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem s a hi 2 2
    simpa [X, L, integral_weighted_eps_sq, integral_epsLinearForm_sq_eq_sum_sq] using h
  have hXL3 : ∫ omega, X omega * L omega ^ 3 ∂mu = 0 := by
    have h := integral_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem s a hi 1 3
    simpa [X, L, integral_weighted_eps] using h
  have h_int_X4 : Integrable (fun omega => X omega ^ 4) mu := by
    simpa [X] using integrable_weighted_eps_pow a i 4
  have h_int_X3L : Integrable (fun omega => X omega ^ 3 * L omega) mu := by
    simpa [X, L] using
      integrable_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem s a hi 3 1
  have h_int_X2L2 : Integrable (fun omega => X omega ^ 2 * L omega ^ 2) mu := by
    simpa [X, L] using
      integrable_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem s a hi 2 2
  have h_int_XL3 : Integrable (fun omega => X omega * L omega ^ 3) mu := by
    simpa [X, L] using
      integrable_weighted_eps_pow_mul_epsLinearForm_pow_of_notMem s a hi 1 3
  have h_int_L4 : Integrable (fun omega => L omega ^ 4) mu := by
    simpa [L] using integrable_epsLinearForm_fourth s a
  have h_int_4X3L : Integrable (fun omega => 4 * (X omega ^ 3 * L omega)) mu :=
    h_int_X3L.const_mul 4
  have h_int_6X2L2 : Integrable (fun omega => 6 * (X omega ^ 2 * L omega ^ 2)) mu :=
    h_int_X2L2.const_mul 6
  have h_int_4XL3 : Integrable (fun omega => 4 * (X omega * L omega ^ 3)) mu :=
    h_int_XL3.const_mul 4
  have h_tail1 :
      Integrable
        (fun omega =>
          4 * (X omega ^ 3 * L omega) +
            (6 * (X omega ^ 2 * L omega ^ 2) +
              (4 * (X omega * L omega ^ 3) + L omega ^ 4))) mu :=
    h_int_4X3L.add (h_int_6X2L2.add (h_int_4XL3.add h_int_L4))
  have h_tail2 :
      Integrable
        (fun omega =>
          6 * (X omega ^ 2 * L omega ^ 2) +
            (4 * (X omega * L omega ^ 3) + L omega ^ 4)) mu :=
    h_int_6X2L2.add (h_int_4XL3.add h_int_L4)
  have h_tail3 :
      Integrable (fun omega => 4 * (X omega * L omega ^ 3) + L omega ^ 4) mu :=
    h_int_4XL3.add h_int_L4
  rw [show
      ∫ omega,
          X omega ^ 4 +
            (4 * (X omega ^ 3 * L omega) +
              (6 * (X omega ^ 2 * L omega ^ 2) +
                (4 * (X omega * L omega ^ 3) + L omega ^ 4))) ∂mu =
        ∫ omega, X omega ^ 4 ∂mu +
          ∫ omega,
            4 * (X omega ^ 3 * L omega) +
              (6 * (X omega ^ 2 * L omega ^ 2) +
                (4 * (X omega * L omega ^ 3) + L omega ^ 4)) ∂mu
      from MeasureTheory.integral_add h_int_X4 h_tail1]
  rw [show
      ∫ omega,
          4 * (X omega ^ 3 * L omega) +
            (6 * (X omega ^ 2 * L omega ^ 2) +
              (4 * (X omega * L omega ^ 3) + L omega ^ 4)) ∂mu =
        ∫ omega, 4 * (X omega ^ 3 * L omega) ∂mu +
          ∫ omega,
            6 * (X omega ^ 2 * L omega ^ 2) +
              (4 * (X omega * L omega ^ 3) + L omega ^ 4) ∂mu
      from MeasureTheory.integral_add h_int_4X3L h_tail2]
  rw [show
      ∫ omega,
          6 * (X omega ^ 2 * L omega ^ 2) +
            (4 * (X omega * L omega ^ 3) + L omega ^ 4) ∂mu =
        ∫ omega, 6 * (X omega ^ 2 * L omega ^ 2) ∂mu +
          ∫ omega, 4 * (X omega * L omega ^ 3) + L omega ^ 4 ∂mu
      from MeasureTheory.integral_add h_int_6X2L2 h_tail3]
  rw [show
      ∫ omega, 4 * (X omega * L omega ^ 3) + L omega ^ 4 ∂mu =
        ∫ omega, 4 * (X omega * L omega ^ 3) ∂mu + ∫ omega, L omega ^ 4 ∂mu
      from MeasureTheory.integral_add h_int_4XL3 h_int_L4]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  rw [hX4, hX3L, hX2L2, hXL3]
  ring



theorem integral_epsLinearForm_fourth_le_three_sum_sq_sq
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ omega, (epsLinearForm s a omega) ^ 4 ∂mu ≤
      3 * (∑ p ∈ s, a p ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [epsLinearForm]
  | insert i s hi ih =>
      have hinsert := integral_epsLinearForm_insert_fourth s a hi
      have hsum : (∑ p ∈ insert i s, a p ^ 2) = a i ^ 2 + ∑ p ∈ s, a p ^ 2 := by
        simp [Finset.sum_insert, hi]
      rw [hinsert, hsum]
      nlinarith [ih, sq_nonneg (a i ^ 2)]



theorem hasSubgaussianMGF_pos_weighted_eps (a : ℕ → ℝ) (p : ℕ) :
    HasSubgaussianMGF (fun omega : Omega => a p * eps omega p)
      (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal) mu := by
  let c : NNReal := ⟨(a p) ^ 2, sq_nonneg (a p)⟩
  have h : HasSubgaussianMGF (fun omega : Omega => a p * eps omega p) (c * 1) mu :=
    (hasSubgaussianMGF_eps p).const_mul (a p)
  have hv : c * 1 = c := mul_one c
  exact Eq.mp (congrArg (fun v : NNReal ↦
    HasSubgaussianMGF (fun omega : Omega => a p * eps omega p) v mu) hv) h



theorem hasSubgaussianMGF_epsLinearForm (s : Finset ℕ) (a : ℕ → ℝ) :
    HasSubgaussianMGF (fun omega : Omega => epsLinearForm s a omega)
      (∑ p ∈ s, (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal)) mu := by
  have hindep :
      iIndepFun (fun p (omega : Omega) => a p * eps omega p) mu := by
    simpa [Function.comp_def] using
      (iIndepFun_eps.comp
        (fun p x => a p * x)
        (fun p => measurable_const_mul (a p)))
  simpa [epsLinearForm] using
    (ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun
      (μ := mu) (X := fun p (omega : Omega) => a p * eps omega p)
      (c := fun p => (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal))
      hindep
      (s := s)
      (fun p _hp => hasSubgaussianMGF_pos_weighted_eps a p))


theorem measure_epsLinearForm_ge_le
    (s : Finset ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {omega | u ≤ epsLinearForm s a omega} ≤
      Real.exp (-u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) := by
  have h :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (μ := mu)
      (X := fun p (omega : Omega) => a p * eps omega p)
      (c := fun p => (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal))
      (s := s)
      (h_indep := by
        simpa [Function.comp_def] using
          (iIndepFun_eps.comp
            (fun p x => a p * x)
            (fun p => measurable_const_mul (a p))))
      (h_subG := by
        intro p _hp
        exact hasSubgaussianMGF_pos_weighted_eps a p)
      (ε := u) hu
  let c (p : ℕ) : NNReal := ⟨(a p) ^ 2, sq_nonneg (a p)⟩
  have hv : ((∑ p ∈ s, c p : NNReal) : ℝ) = ∑ p ∈ s, a p ^ 2 :=
    NNReal.coe_sum s c
  rw [hv] at h
  exact h



theorem measure_weighted_eps_neg_sum_ge_le
    (s : Finset ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {omega | u ≤ ∑ p ∈ s, (-(a p) * eps omega p)} ≤
      Real.exp (-u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) := by
  have h :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (μ := mu) (X := fun p (omega : Omega) => -(a p) * eps omega p)
      (c := fun p => (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal))
      (s := s)
      (h_indep := by
        simpa [Function.comp_def] using
          (iIndepFun_eps.comp
            (fun p x => -(a p) * x)
            (fun p => measurable_const_mul (-(a p)))))
      (h_subG := by
        intro p _hp
        exact hasSubgaussianMGF_weighted_eps a p)
      (ε := u) hu
  let c (p : ℕ) : NNReal := ⟨(a p) ^ 2, sq_nonneg (a p)⟩
  have hv : ((∑ p ∈ s, c p : NNReal) : ℝ) = ∑ p ∈ s, a p ^ 2 :=
    NNReal.coe_sum s c
  rw [hv] at h
  exact h



theorem real_exp_neg_mul_log_le_inv_pow_nat {b A : ℝ} (n : ℕ)
    (hb : 1 ≤ b) (hA : (n : ℝ) ≤ A) :
    Real.exp (-(A * Real.log b)) ≤ (b ^ n)⁻¹ := by
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hlog_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb
  have hexp_le :
      Real.exp (-(A * Real.log b)) ≤ Real.exp (-((n : ℝ) * Real.log b)) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hpow : (b ^ n : ℝ) = Real.exp (Real.log b * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbpos]
  have hrhs : (b ^ n)⁻¹ = Real.exp (-((n : ℝ) * Real.log b)) := by
    rw [hpow, ← Real.exp_neg]
    congr 1
    ring
  simpa [hrhs] using hexp_le



theorem real_exp_neg_smallProductExponent_log_le_inv_pow_fourteen {b : ℝ}
    (hb : 1 ≤ b) :
    Real.exp (-(((81 : ℝ) / 5) * Real.log b)) ≤ (b ^ 14)⁻¹ :=
  real_exp_neg_mul_log_le_inv_pow_nat 14 hb (by norm_num)




theorem smallProductHoeffdingExponent_ge_of_variance_proxy {L variance : ℝ}
    (hL : 0 ≤ L) (hvariance_pos : 0 < variance)
    (hvariance : variance ≤ 1000 * L) :
    ((81 : ℝ) / 5) * L ≤ (((9 : ℝ) / 5) * 100 * L) ^ 2 / (2 * variance) := by
  have hden_pos : 0 < 2 * variance := by nlinarith
  have hcoeff_nonneg : 0 ≤ ((81 : ℝ) / 5) * L := by positivity
  have hden_bound : 2 * variance ≤ 2000 * L := by nlinarith
  have hmul :
      ((81 : ℝ) / 5) * L * (2 * variance) ≤ (((9 : ℝ) / 5) * 100 * L) ^ 2 := by
    calc
      ((81 : ℝ) / 5) * L * (2 * variance)
          ≤ ((81 : ℝ) / 5) * L * (2000 * L) :=
            mul_le_mul_of_nonneg_left hden_bound hcoeff_nonneg
      _ = (((9 : ℝ) / 5) * 100 * L) ^ 2 := by ring
  exact (le_div_iff₀ hden_pos).mpr hmul





theorem smallProductHoeffdingExponent_log_ge_of_variance_proxy {b variance : ℝ}
    (hb : 1 ≤ b) (hvariance_pos : 0 < variance)
    (hvariance : variance ≤ 10 * 100 * Real.log b) :
    ((81 : ℝ) / 5) * Real.log b ≤
      (((9 : ℝ) / 5) * 100 * Real.log b) ^ 2 / (2 * variance) :=
  smallProductHoeffdingExponent_ge_of_variance_proxy
    (L := Real.log b) (variance := variance) (Real.log_nonneg hb) hvariance_pos
    (by nlinarith)




theorem smallProduct_log_floor_bound_of_mean_lower {L mean floor : ℝ}
    (hmean : -(((11 : ℝ) / 5) * 100 * L) ≤ mean)
    (hfloor : Real.log floor ≤ -(4 * 100 * L)) :
    Real.log floor ≤ mean - ((9 : ℝ) / 5) * 100 * L := by
  nlinarith





theorem smallProduct_log_factor_identity_eps
    (omega : Omega) (p : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * Real.log (1 + eps omega p * x) =
      Real.log (1 - x ^ 2) + eps omega p * Real.log ((1 + x) / (1 - x)) := by
  have h1mx : 1 - x ≠ 0 := by nlinarith
  have h1px : 1 + x ≠ 0 := by nlinarith
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  unfold eps
  cases h : omega p
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul]
    rw [hsq, Real.log_mul h1mx h1px, Real.log_div h1px h1mx]
    ring_nf
  · simp only [↓reduceIte, one_mul]
    rw [hsq, Real.log_mul h1mx h1px, Real.log_div h1px h1mx]
    ring_nf


theorem smallProduct_factor_pos_eps
    (omega : Omega) (p : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 1 + eps omega p * x := by
  unfold eps
  cases h : omega p
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul]
    nlinarith
  · simp only [↓reduceIte, one_mul]
    nlinarith


theorem smallProduct_log_weight_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.log ((1 + x) / (1 - x)) := by
  have hden : 0 < 1 - x := by nlinarith
  refine Real.log_pos ?_
  rw [one_lt_div hden]
  nlinarith



theorem smallProduct_prod_pos_eps
    (omega : Omega) (s : Finset ℕ) (x : ℕ → ℝ)
    (hx0 : ∀ q ∈ s, 0 < x q) (hx1 : ∀ q ∈ s, x q < 1) :
    0 < ∏ q ∈ s, (1 + eps omega q * x q) := by
  exact Finset.prod_pos fun q hq => smallProduct_factor_pos_eps omega q (hx0 q hq) (hx1 q hq)



theorem smallProduct_prod_sq_pos_eps
    (omega : Omega) (s : Finset ℕ) (x : ℕ → ℝ)
    (hx0 : ∀ q ∈ s, 0 < x q) (hx1 : ∀ q ∈ s, x q < 1) :
    0 < (∏ q ∈ s, (1 + eps omega q * x q)) ^ 2 := by
  exact pow_pos (smallProduct_prod_pos_eps omega s x hx0 hx1) 2



theorem smallProduct_log_weight_sq_sum_pos_of_nonempty
    (s : Finset ℕ) (x : ℕ → ℝ) (hne : s.Nonempty)
    (hx0 : ∀ q ∈ s, 0 < x q) (hx1 : ∀ q ∈ s, x q < 1) :
    0 < ∑ q ∈ s, Real.log ((1 + x q) / (1 - x q)) ^ 2 := by
  rcases hne with ⟨q, hq⟩
  refine Finset.sum_pos' ?_ ⟨q, hq, ?_⟩
  · intro r _hr
    exact sq_nonneg _
  · exact sq_pos_of_ne_zero (ne_of_gt (smallProduct_log_weight_pos (hx0 q hq) (hx1 q hq)))



theorem smallProduct_inv_sqrt_natCast_pos {q : ℕ} (hq : 0 < q) :
    0 < (Real.sqrt (q : ℝ))⁻¹ := by
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq))



theorem smallProduct_inv_sqrt_natCast_lt_one {q : ℕ} (hq : 2 ≤ q) :
    (Real.sqrt (q : ℝ))⁻¹ < 1 := by
  have hqreal : (1 : ℝ) < q := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hq)
  have hsqrt_gt : 1 < Real.sqrt (q : ℝ) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (q : ℝ) := Real.sqrt_lt_sqrt zero_le_one hqreal
  exact inv_lt_one_of_one_lt₀ hsqrt_gt



theorem smallProduct_inv_sqrt_natCast_sq_eq_inv_nat {q : ℕ} (hq : 0 < q) :
    ((Real.sqrt (q : ℝ))⁻¹) ^ 2 = ((q : ℝ)⁻¹) := by
  have hnonneg : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  rw [inv_pow, Real.sq_sqrt hnonneg]



theorem smallProduct_inv_sqrt_mean_sum_eq_inv_nat
    (s : Finset ℕ) (hpos : ∀ q, q ∈ s → 0 < q) :
    (∑ q ∈ s, Real.log (1 - ((Real.sqrt (q : ℝ))⁻¹) ^ 2)) =
      ∑ q ∈ s, Real.log (1 - ((q : ℝ)⁻¹)) := by
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [smallProduct_inv_sqrt_natCast_sq_eq_inv_nat (hpos q hq)]


theorem smallProduct_neg_log_one_sub_le_add_two_mul_sq {x : ℝ}
    (hx0 : 0 ≤ x) (hx_half : x ≤ (1 : ℝ) / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hden_pos : 0 < 1 - x := by linarith
  have hlog_lower : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) :=
    Real.one_sub_inv_le_log_of_pos hden_pos
  have hlog_upper : -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
    linarith
  have hfrac_eq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [hden_pos.ne']
    ring
  have hfrac_le : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hden_pos]
    have hlin_nonneg : 0 ≤ 1 - 2 * x := by linarith
    have hprod_nonneg : 0 ≤ x * x * (1 - 2 * x) :=
      mul_nonneg (mul_nonneg hx0 hx0) hlin_nonneg
    nlinarith
  exact hlog_upper.trans (by simpa [hfrac_eq] using hfrac_le)



theorem smallProduct_neg_log_one_sub_inv_natCast_le {q : ℕ} (hq : 2 ≤ q) :
    -Real.log (1 - ((q : ℝ)⁻¹)) ≤ ((q : ℝ)⁻¹) + 2 * ((q : ℝ)⁻¹) ^ 2 := by
  have hqreal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hx0 : 0 ≤ ((q : ℝ)⁻¹) := by positivity
  have hx_half : ((q : ℝ)⁻¹) ≤ (1 : ℝ) / 2 := by
    have hle := one_div_le_one_div_of_le (a := (2 : ℝ)) (b := (q : ℝ))
      (by norm_num) hqreal
    simpa [one_div] using hle
  exact smallProduct_neg_log_one_sub_le_add_two_mul_sq hx0 hx_half




theorem smallProduct_primeLogMeanLower_of_reciprocal_bounds
    (s : Finset ℕ) (hge_two : ∀ q, q ∈ s → 2 ≤ q) {A B C : ℝ}
    (hrecip : (∑ q ∈ s, ((q : ℝ)⁻¹)) ≤ A)
    (hrecip_sq : (∑ q ∈ s, ((q : ℝ)⁻¹) ^ 2) ≤ B)
    (hC : A + 2 * B ≤ C) :
    -C ≤ ∑ q ∈ s, Real.log (1 - ((q : ℝ)⁻¹)) := by
  have hpoint :
      ∀ q ∈ s,
        -Real.log (1 - ((q : ℝ)⁻¹)) ≤ ((q : ℝ)⁻¹) + 2 * ((q : ℝ)⁻¹) ^ 2 := by
    intro q hq
    exact smallProduct_neg_log_one_sub_inv_natCast_le (hge_two q hq)
  have hsum :
      (∑ q ∈ s, -Real.log (1 - ((q : ℝ)⁻¹))) ≤
        ∑ q ∈ s, (((q : ℝ)⁻¹) + 2 * ((q : ℝ)⁻¹) ^ 2) :=
    Finset.sum_le_sum hpoint
  have hsum_bound :
      (∑ q ∈ s, (((q : ℝ)⁻¹) + 2 * ((q : ℝ)⁻¹) ^ 2)) ≤ C := by
    calc
      (∑ q ∈ s, (((q : ℝ)⁻¹) + 2 * ((q : ℝ)⁻¹) ^ 2))
          = (∑ q ∈ s, ((q : ℝ)⁻¹)) + 2 * ∑ q ∈ s, ((q : ℝ)⁻¹) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ A + 2 * B := by nlinarith
      _ ≤ C := hC
  have hneg_sum :
      -(∑ q ∈ s, Real.log (1 - ((q : ℝ)⁻¹))) ≤ C := by
    rw [← Finset.sum_neg_distrib]
    exact hsum.trans hsum_bound
  linarith




theorem smallProduct_two_log_le_sub_inv {r : ℝ} (hr : 1 ≤ r) :
    2 * Real.log r ≤ r - r⁻¹ := by
  let f : ℝ → ℝ := fun t => t - t⁻¹ - 2 * Real.log t
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) ?_ ?_ ?_
    · have hcont_id : ContinuousOn (fun t : ℝ => t) (Set.Ici (1 : ℝ)) :=
        continuous_id.continuousOn
      have hcont_inv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) :=
        hcont_id.inv₀ (by
          intro t ht
          have ht1 : (1 : ℝ) ≤ t := ht
          linarith)
      have hcont_log : ContinuousOn (fun t : ℝ => Real.log t) (Set.Ici (1 : ℝ)) :=
        hcont_id.log (by
          intro t ht
          have ht1 : (1 : ℝ) ≤ t := ht
          linarith)
      exact (hcont_id.sub hcont_inv).sub (hcont_log.const_mul 2)
    · intro x hx
      have hx_gt : 1 < x := by simpa using hx
      have hx_ne : x ≠ 0 := by linarith
      exact (((differentiableAt_id.sub (differentiableAt_inv hx_ne)).sub
        ((Real.differentiableAt_log hx_ne).const_mul 2)).differentiableWithinAt)
    · intro x hx
      have hx_gt : 1 < x := by simpa using hx
      have hx_ne : x ≠ 0 := by linarith
      have hderiv : deriv f x = 1 + (x ^ 2)⁻¹ - 2 * x⁻¹ := by
        have hhas :
            HasDerivAt (fun t : ℝ => t - t⁻¹ - 2 * Real.log t)
              (1 + (x ^ 2)⁻¹ - 2 * x⁻¹) x := by
          convert (((hasDerivAt_id x).sub (hasDerivAt_inv hx_ne)).sub
            ((Real.hasDerivAt_log hx_ne).const_mul 2)) using 1
          all_goals first | rfl | ring_nf <;> rfl
        exact hhas.deriv
      rw [hderiv]
      have hx_pos : 0 < x := by linarith
      have hnonneg : 0 ≤ ((x - 1) ^ 2) / (x ^ 2) := by positivity
      convert hnonneg using 1
      field_simp [hx_ne]
      ring
  have hfr_nonneg : 0 ≤ f r := by
    have hle := hmono (by simp) (by simpa using hr) hr
    simpa [f] using hle
  linarith


theorem smallProduct_log_ratio_le_two_mul_div_one_sub_sq {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x ^ 2) := by
  have hden_pos : 0 < 1 - x := by linarith
  have hnum_pos : 0 < 1 + x := by linarith
  have hquad_pos : 0 < 1 - x ^ 2 := by
    nlinarith [mul_pos hden_pos hnum_pos]
  have hratio_one : 1 ≤ (1 + x) / (1 - x) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hlog := smallProduct_two_log_le_sub_inv hratio_one
  have hsub_eq :
      (1 + x) / (1 - x) - (1 - x) / (1 + x) = 4 * x / (1 - x ^ 2) := by
    field_simp [hden_pos.ne', hnum_pos.ne', hquad_pos.ne']
    ring
  have htwolog : 2 * Real.log ((1 + x) / (1 - x)) ≤ 4 * x / (1 - x ^ 2) := by
    simpa [hsub_eq] using hlog
  have hfour_eq : 4 * x / (1 - x ^ 2) = 2 * (2 * x / (1 - x ^ 2)) := by
    ring
  nlinarith



theorem smallProduct_log_ratio_sq_le_four_sq_add_twentyfour_fourth {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hx_sq_half : x ^ 2 ≤ (1 : ℝ) / 2) :
    Real.log ((1 + x) / (1 - x)) ^ 2 ≤ 4 * x ^ 2 + 24 * x ^ 4 := by
  have hden_pos : 0 < 1 - x := by linarith
  have hratio_one : 1 ≤ (1 + x) / (1 - x) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log ((1 + x) / (1 - x)) :=
    Real.log_nonneg hratio_one
  have hlog_le := smallProduct_log_ratio_le_two_mul_div_one_sub_sq hx0 hx1
  have hden_sq_pos : 0 < 1 - x ^ 2 := by nlinarith [sq_nonneg x]
  have hM_nonneg : 0 ≤ 2 * x / (1 - x ^ 2) := by positivity
  have hsq_le :
      Real.log ((1 + x) / (1 - x)) ^ 2 ≤ (2 * x / (1 - x ^ 2)) ^ 2 := by
    rw [sq_le_sq]
    rwa [abs_of_nonneg hlog_nonneg, abs_of_nonneg hM_nonneg]
  have hM_sq_le :
      (2 * x / (1 - x ^ 2)) ^ 2 ≤ 4 * x ^ 2 + 24 * x ^ 4 := by
    rw [div_pow]
    rw [div_le_iff₀ (sq_pos_of_pos hden_sq_pos)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 2 - (1 / 2 : ℝ))]
  exact hsq_le.trans hM_sq_le



theorem smallProduct_log_weight_sq_inv_sqrt_natCast_le {q : ℕ} (hq : 2 ≤ q) :
    Real.log ((1 + (Real.sqrt (q : ℝ))⁻¹) /
      (1 - (Real.sqrt (q : ℝ))⁻¹)) ^ 2 ≤
      4 * ((q : ℝ)⁻¹) + 24 * ((q : ℝ)⁻¹) ^ 2 := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hx0 : 0 ≤ (Real.sqrt (q : ℝ))⁻¹ := by positivity
  have hx1 : (Real.sqrt (q : ℝ))⁻¹ < 1 :=
    smallProduct_inv_sqrt_natCast_lt_one hq
  have hx2 : ((Real.sqrt (q : ℝ))⁻¹) ^ 2 = ((q : ℝ)⁻¹) :=
    smallProduct_inv_sqrt_natCast_sq_eq_inv_nat hq_pos
  have hx4 : ((Real.sqrt (q : ℝ))⁻¹) ^ 4 = ((q : ℝ)⁻¹) ^ 2 := by
    calc
      ((Real.sqrt (q : ℝ))⁻¹) ^ 4 = (((Real.sqrt (q : ℝ))⁻¹) ^ 2) ^ 2 := by
        ring
      _ = ((q : ℝ)⁻¹) ^ 2 := by rw [hx2]
  have hx_sq_half : ((Real.sqrt (q : ℝ))⁻¹) ^ 2 ≤ (1 : ℝ) / 2 := by
    rw [hx2]
    have hqreal : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hle := one_div_le_one_div_of_le (a := (2 : ℝ)) (b := (q : ℝ))
      (by norm_num) hqreal
    simpa [one_div] using hle
  have h := smallProduct_log_ratio_sq_le_four_sq_add_twentyfour_fourth hx0 hx1
    hx_sq_half
  simpa [hx2, hx4] using h


theorem smallProduct_logWeightSqSum_le_of_reciprocal_bounds
    (s : Finset ℕ) (hge_two : ∀ q, q ∈ s → 2 ≤ q) {A B C : ℝ}
    (hrecip : (∑ q ∈ s, ((q : ℝ)⁻¹)) ≤ A)
    (hrecip_sq : (∑ q ∈ s, ((q : ℝ)⁻¹) ^ 2) ≤ B)
    (hC : 4 * A + 24 * B ≤ C) :
    (∑ q ∈ s,
      Real.log ((1 + (Real.sqrt (q : ℝ))⁻¹) /
        (1 - (Real.sqrt (q : ℝ))⁻¹)) ^ 2) ≤ C := by
  have hpoint :
      ∀ q ∈ s,
        Real.log ((1 + (Real.sqrt (q : ℝ))⁻¹) /
          (1 - (Real.sqrt (q : ℝ))⁻¹)) ^ 2 ≤
          4 * ((q : ℝ)⁻¹) + 24 * ((q : ℝ)⁻¹) ^ 2 := by
    intro q hq
    exact smallProduct_log_weight_sq_inv_sqrt_natCast_le (hge_two q hq)
  have hsum :
      (∑ q ∈ s,
        Real.log ((1 + (Real.sqrt (q : ℝ))⁻¹) /
          (1 - (Real.sqrt (q : ℝ))⁻¹)) ^ 2) ≤
        ∑ q ∈ s, (4 * ((q : ℝ)⁻¹) + 24 * ((q : ℝ)⁻¹) ^ 2) :=
    Finset.sum_le_sum hpoint
  have hsum_bound :
      (∑ q ∈ s, (4 * ((q : ℝ)⁻¹) + 24 * ((q : ℝ)⁻¹) ^ 2)) ≤ C := by
    calc
      (∑ q ∈ s, (4 * ((q : ℝ)⁻¹) + 24 * ((q : ℝ)⁻¹) ^ 2))
          = 4 * (∑ q ∈ s, ((q : ℝ)⁻¹)) +
              24 * ∑ q ∈ s, ((q : ℝ)⁻¹) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 * A + 24 * B := by nlinarith
      _ ≤ C := hC
  exact hsum.trans hsum_bound




theorem smallProduct_log_prod_decomposition_eps
    (omega : Omega) (s : Finset ℕ) (x : ℕ → ℝ)
    (hx0 : ∀ q ∈ s, 0 < x q) (hx1 : ∀ q ∈ s, x q < 1) :
    Real.log ((∏ q ∈ s, (1 + eps omega q * x q)) ^ 2) =
      (∑ q ∈ s, Real.log (1 - x q ^ 2)) +
        ∑ q ∈ s, eps omega q * Real.log ((1 + x q) / (1 - x q)) := by
  have hfactor_ne : ∀ q ∈ s, 1 + eps omega q * x q ≠ 0 := by
    intro q hq
    exact (smallProduct_factor_pos_eps omega q (hx0 q hq) (hx1 q hq)).ne'
  rw [Real.log_pow, Real.log_prod hfactor_ne]
  rw [Finset.mul_sum]
  calc
    (∑ q ∈ s, 2 * Real.log (1 + eps omega q * x q))
        = ∑ q ∈ s, (Real.log (1 - x q ^ 2) +
            eps omega q * Real.log ((1 + x q) / (1 - x q))) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          exact smallProduct_log_factor_identity_eps omega q (hx0 q hq) (hx1 q hq)
    _ = (∑ q ∈ s, Real.log (1 - x q ^ 2)) +
          ∑ q ∈ s, eps omega q * Real.log ((1 + x q) / (1 - x q)) := by
          rw [Finset.sum_add_distrib]



theorem smallProduct_bad_subset_weighted_eps_neg_sum_of_log_decomposition
    (X : Omega → ℝ) (floor mean threshold : ℝ) (s : Finset ℕ) (weight : ℕ → ℝ)
    (hX_pos : ∀ omega, 0 < X omega)
    (hlog :
      ∀ omega, Real.log (X omega) = mean + ∑ q ∈ s, eps omega q * weight q)
    (hfloor : Real.log floor ≤ mean - threshold) :
    {omega | X omega < floor} ⊆
      {omega | threshold ≤ ∑ q ∈ s, (-(weight q) * eps omega q)} := by
  intro omega hbad
  let S : ℝ := ∑ q ∈ s, weight q * eps omega q
  have hS_eq : S = ∑ q ∈ s, eps omega q * weight q := by
    dsimp [S]
    refine Finset.sum_congr rfl ?_
    intro q _hq
    ring
  have hmain : mean + S < mean - threshold := by
    calc
      mean + S = mean + ∑ q ∈ s, eps omega q * weight q := by rw [hS_eq]
      _ = Real.log (X omega) := (hlog omega).symm
      _ < Real.log floor := Real.log_lt_log (hX_pos omega) hbad
      _ ≤ mean - threshold := hfloor
  have htail : threshold ≤ -S := by linarith
  have hsum_neg : ∑ q ∈ s, (-(weight q) * eps omega q) = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro q _hq
    ring
  simpa [hsum_neg] using htail




theorem measure_event_le_inv_pow_fourteen_of_subset_weighted_eps_neg_sum_ge
    {bad : Set Omega} (s : Finset ℕ) (a : ℕ → ℝ) {u b : ℝ}
    (hu : 0 ≤ u) (hb : 1 ≤ b)
    (hbad : bad ⊆ {omega | u ≤ ∑ p ∈ s, (-(a p) * eps omega p)})
    (hexp :
      ((81 : ℝ) / 5) * Real.log b ≤ u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) :
    mu.real bad ≤ (b ^ 14)⁻¹ := by
  have htail :
      mu.real {omega | u ≤ ∑ p ∈ s, (-(a p) * eps omega p)} ≤
        Real.exp (-u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) :=
    measure_weighted_eps_neg_sum_ge_le s a hu
  have hexp_tail :
      Real.exp (-u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) ≤
        Real.exp (-(((81 : ℝ) / 5) * Real.log b)) := by
    rw [Real.exp_le_exp]
    simpa [neg_div] using neg_le_neg hexp
  exact (measureReal_mono hbad).trans
    (htail.trans (hexp_tail.trans
      (real_exp_neg_smallProductExponent_log_le_inv_pow_fourteen hb)))

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/SquareConvolution.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem1144


noncomputable def gSquarefree (omega : Omega) (n : ℕ) : ℝ := by
  classical
  exact if Squarefree n then f omega n else 0


noncomputable def squareDivisors (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun d => d ^ 2 ∣ n


noncomputable def squareSmoothing (omega : Omega) (n : ℕ) : ℝ :=
  ∑ d ∈ squareDivisors n, gSquarefree omega (n / d ^ 2)


noncomputable def GSquarefree (omega : Omega) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, gSquarefree omega n



@[simp] theorem gSquarefree_of_squarefree
    (omega : Omega) {n : ℕ} (hn : Squarefree n) :
    gSquarefree omega n = f omega n := by
  simp [gSquarefree, hn]


@[simp] theorem gSquarefree_of_not_squarefree
    (omega : Omega) {n : ℕ} (hn : ¬ Squarefree n) :
    gSquarefree omega n = 0 := by
  simp [gSquarefree, hn]


theorem measurable_gSquarefree (n : ℕ) :
    Measurable fun omega : Omega => gSquarefree omega n := by
  by_cases hn : Squarefree n
  · simpa [gSquarefree, hn] using measurable_f n
  · simp [gSquarefree, hn]



theorem measurable_GSquarefree (N : ℕ) :
    Measurable fun omega : Omega => GSquarefree omega N := by
  unfold GSquarefree
  exact Finset.measurable_sum _ fun n _ => measurable_gSquarefree n


theorem mem_squareDivisors {d n : ℕ} :
    d ∈ squareDivisors n ↔ 1 ≤ d ∧ d ≤ n ∧ d ^ 2 ∣ n := by
  simp [squareDivisors, and_assoc]



theorem squareDivisors_pos {d n : ℕ} (hd : d ∈ squareDivisors n) :
    0 < d :=
  lt_of_lt_of_le zero_lt_one (mem_squareDivisors.mp hd).1


theorem squareDivisors_sq_dvd {d n : ℕ} (hd : d ∈ squareDivisors n) :
    d ^ 2 ∣ n :=
  (mem_squareDivisors.mp hd).2.2








theorem card_square_multipliers_le (n d : ℕ) (hdpos : 0 < d) :
    ((Finset.Icc 1 n).filter fun k => k ^ 2 * d ≤ n).card =
      Nat.sqrt (n / d) := by
  classical
  have hfin :
      ((Finset.Icc 1 n).filter fun k => k ^ 2 * d ≤ n) =
        Finset.Icc 1 (Nat.sqrt (n / d)) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk_pos : 1 ≤ k := hk.1.1
      have hk2_le_div : k ^ 2 ≤ n / d := by
        rw [Nat.le_div_iff_mul_le hdpos]
        simpa [Nat.mul_comm] using hk.2
      exact Finset.mem_Icc.mpr ⟨hk_pos, (Nat.le_sqrt').mpr hk2_le_div⟩
    · intro hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : 1 ≤ k := hk.1
      have hk2_le_div : k ^ 2 ≤ n / d :=
        (Nat.le_sqrt').mp hk.2
      have hmul : k ^ 2 * d ≤ n := by
        rw [Nat.le_div_iff_mul_le hdpos] at hk2_le_div
        simpa [Nat.mul_comm] using hk2_le_div
      have hk_le_n : k ≤ n := by
        have hd_one : 1 ≤ d := Nat.succ_le_of_lt hdpos
        have hk_le_sq : k ≤ k ^ 2 := by
          simpa [pow_two] using Nat.le_mul_self k
        have hsq_le_prod : k ^ 2 ≤ k ^ 2 * d :=
          Nat.le_mul_of_pos_right (k ^ 2) hdpos
        exact le_trans hk_le_sq (le_trans hsq_le_prod hmul)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_n⟩, hmul⟩
  rw [hfin]
  simp



theorem GSquarefree_div_sq_eq_squareMultiplierFilter
    (omega : Omega) (n k : ℕ) (hkpos : 0 < k) :
    GSquarefree omega (n / k ^ 2) =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => k ^ 2 * d ≤ n),
        gSquarefree omega d := by
  classical
  unfold GSquarefree
  have hk2pos : 0 < k ^ 2 := Nat.pow_pos (n := 2) hkpos
  have hfin :
      Finset.Icc 1 (n / k ^ 2) =
        (Finset.Icc 1 n).filter (fun d => k ^ 2 * d ≤ n) := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_Icc] at hd
      have hmul : k ^ 2 * d ≤ n := by
        rw [Nat.le_div_iff_mul_le hk2pos] at hd
        simpa [Nat.mul_comm] using hd.2
      have hd_le_n : d ≤ n := by
        exact le_trans hd.2 (Nat.div_le_self n (k ^ 2))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd.1, hd_le_n⟩, hmul⟩
    · intro hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      have hle_div : d ≤ n / k ^ 2 := by
        rw [Nat.le_div_iff_mul_le hk2pos]
        simpa [Nat.mul_comm] using hd.2
      exact Finset.mem_Icc.mpr ⟨hd.1.1, hle_div⟩
  rw [hfin]




theorem sum_GSquarefree_div_sq_eq_squareMultiplierCount
    (omega : Omega) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, GSquarefree omega (n / k ^ 2)) =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
  classical
  calc
    (∑ k ∈ Finset.Icc 1 n, GSquarefree omega (n / k ^ 2))
        =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ d ∈ (Finset.Icc 1 n).filter (fun d => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        exact
          GSquarefree_div_sq_eq_squareMultiplierFilter omega n k
            ((Finset.mem_Icc.mp hk).1)
    _ =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ d ∈ Finset.Icc 1 n,
          if k ^ 2 * d ≤ n then gSquarefree omega d else 0 := by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        rw [Finset.sum_filter]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.Icc 1 n,
          if k ^ 2 * d ≤ n then gSquarefree omega d else 0 := by
        exact Finset.sum_comm
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
        refine Finset.sum_congr rfl ?_
        intro d _hd
        rw [Finset.sum_filter]




theorem sfKernel_eq_of_sq_mul_squarefree
    {n d u : ℕ} (hu : u ≠ 0) (hd : Squarefree d)
    (h : u ^ 2 * d = n) :
    sfKernel n = sfKernel d := by
  ext p
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hfac :
      n.factorization p =
        2 * u.factorization p + d.factorization p := by
    rw [← h]
    have hmul :=
      congrArg (fun q : ℕ →₀ ℕ => q p)
        (Nat.factorization_mul (pow_ne_zero 2 hu) hd_ne)
    simpa [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      two_mul] using hmul
  rw [mem_sfKernel_iff_odd_factorization,
    mem_sfKernel_iff_odd_factorization, hfac]
  have heven : Even (2 * u.factorization p) :=
    ⟨u.factorization p, by ring⟩
  constructor
  · intro hodd
    exact (Nat.odd_add'.mp hodd).mpr heven
  · intro hodd
    exact Even.add_odd heven hodd



theorem mem_sfKernel_iff_dvd_of_squarefree
    {d p : ℕ} (hd : Squarefree d) (hp : Nat.Prime p) :
    p ∈ sfKernel d ↔ p ∣ d := by
  rw [mem_sfKernel_iff_odd_factorization]
  constructor
  · intro hodd
    by_contra hnot
    have hzero : d.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hzero] at hodd
    exact Nat.not_odd_zero hodd
  · intro hpd
    have hone : d.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree hd hp hpd
    rw [hone]
    norm_num


theorem eq_of_squarefree_of_sfKernel_eq
    {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hker : sfKernel a = sfKernel b) :
    a = b := by
  rw [Nat.Squarefree.ext_iff ha hb]
  intro p hp
  rw [← mem_sfKernel_iff_dvd_of_squarefree ha hp,
    ← mem_sfKernel_iff_dvd_of_squarefree hb hp, hker]


theorem f_eq_of_sq_mul_squarefree
    (omega : Omega) {n a u : ℕ} (hu : u ≠ 0)
    (ha : Squarefree a) (h : u ^ 2 * a = n) :
    f omega n = f omega a := by
  rw [f, sfKernel_eq_of_sq_mul_squarefree hu ha h, f]



theorem squareDivisor_eq_of_squarefree_quotient
    {n a u d : ℕ} (hu : 0 < u) (ha : Squarefree a)
    (h : u ^ 2 * a = n) (hd : d ∈ squareDivisors n)
    (hq : Squarefree (n / d ^ 2)) :
    d = u := by
  let q : ℕ := n / d ^ 2
  have hdvd : d ^ 2 ∣ n := squareDivisors_sq_dvd hd
  have hdpos : 0 < d := squareDivisors_pos hd
  have hqdef : q = n / d ^ 2 := rfl
  have hd_decomp : d ^ 2 * q = n := by
    simpa [q] using Nat.mul_div_cancel' hdvd
  have hq_eq_a : q = a := by
    have hker_q : sfKernel n = sfKernel q :=
      sfKernel_eq_of_sq_mul_squarefree hdpos.ne' (by simpa [q] using hq)
        hd_decomp
    have hker_a : sfKernel n = sfKernel a :=
      sfKernel_eq_of_sq_mul_squarefree hu.ne' ha h
    exact
      eq_of_squarefree_of_sfKernel_eq
        (by simpa [q] using hq) ha (by rw [← hker_q, hker_a])
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hsquares : d ^ 2 = u ^ 2 := by
    apply Nat.mul_right_cancel ha_pos
    calc
      d ^ 2 * a = d ^ 2 * q := by rw [hq_eq_a]
      _ = n := hd_decomp
      _ = u ^ 2 * a := h.symm
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsquares

theorem f_eq_squareSmoothing
  (omega : Omega) {n : ℕ} (hn : 0 < n) :
  f omega n = squareSmoothing omega n := by
  classical
  rcases Nat.sq_mul_squarefree_of_pos hn with
    ⟨a, u, ha_pos, hu_pos, hdecomp, ha_sf⟩
  have hu_mem : u ∈ squareDivisors n := by
    rw [mem_squareDivisors]
    have hu_le_sq : u ≤ u ^ 2 := by
      simpa [pow_two] using Nat.le_mul_self u
    have hu_sq_le_n : u ^ 2 ≤ n := by
      rw [← hdecomp]
      exact Nat.le_mul_of_pos_right (u ^ 2) ha_pos
    exact
      ⟨Nat.succ_le_of_lt hu_pos, le_trans hu_le_sq hu_sq_le_n,
        ⟨a, hdecomp.symm⟩⟩
  have hquot_u : n / u ^ 2 = a := by
    rw [← hdecomp]
    exact Nat.mul_div_right a (Nat.pow_pos (n := 2) hu_pos)
  symm
  unfold squareSmoothing
  rw [Finset.sum_eq_single u]
  · rw [hquot_u, gSquarefree_of_squarefree omega ha_sf]
    exact
      (f_eq_of_sq_mul_squarefree (omega := omega) (n := n) (a := a) (u := u)
        hu_pos.ne' ha_sf hdecomp).symm
  · intro d hd hdu
    by_cases hq : Squarefree (n / d ^ 2)
    · have hdu_eq : d = u :=
        squareDivisor_eq_of_squarefree_quotient hu_pos ha_sf hdecomp hd hq
      exact (hdu hdu_eq).elim
    · simp [gSquarefree, hq]
  · intro hu_not
    exact (hu_not hu_mem).elim


theorem S_eq_sum_squareSmoothing
  (omega : Omega) (N : ℕ) :
  S omega N = ∑ n ∈ Finset.Icc 1 N, squareSmoothing omega n := by
  rw [S]
  refine Finset.sum_congr rfl ?_
  intro n hn
  exact f_eq_squareSmoothing omega ((Finset.mem_Icc.mp hn).1)


theorem sum_square_multiples_eq_GSquarefree
    (omega : Omega) (N k : ℕ) (hkpos : 0 < k) :
    (∑ n ∈ Finset.Icc 1 N,
        if k ^ 2 ∣ n then gSquarefree omega (n / k ^ 2) else 0) =
      GSquarefree omega (N / k ^ 2) := by
  classical
  rw [← Finset.sum_filter]
  rw [GSquarefree_div_sq_eq_squareMultiplierFilter omega N k hkpos]
  have hk2pos : 0 < k ^ 2 := Nat.pow_pos (n := 2) hkpos
  exact Finset.sum_bij
    (fun n _hn => n / k ^ 2)
    (fun n hn => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn.1.1
      have hle_sq : k ^ 2 ≤ n := Nat.le_of_dvd hn_pos hn.2
      have hquot_pos : 0 < n / k ^ 2 := Nat.div_pos hle_sq hk2pos
      have hmul_eq : k ^ 2 * (n / k ^ 2) = n :=
        Nat.mul_div_cancel' hn.2
      exact
        ⟨⟨Nat.succ_le_of_lt hquot_pos,
            le_trans (Nat.div_le_self n (k ^ 2)) hn.1.2⟩,
          by simpa [hmul_eq] using hn.1.2⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hmul₁ : k ^ 2 * (n₁ / k ^ 2) = n₁ :=
        Nat.mul_div_cancel' hn₁.2
      have hmul₂ : k ^ 2 * (n₂ / k ^ 2) = n₂ :=
        Nat.mul_div_cancel' hn₂.2
      have hmul_div_eq : k ^ 2 * (n₁ / k ^ 2) = k ^ 2 * (n₂ / k ^ 2) :=
        congrArg (fun q => k ^ 2 * q) hEq
      calc
        n₁ = k ^ 2 * (n₁ / k ^ 2) := hmul₁.symm
        _ = k ^ 2 * (n₂ / k ^ 2) := hmul_div_eq
        _ = n₂ := hmul₂)
    (fun d hd => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      refine ⟨k ^ 2 * d, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd.1.1
        have hprod_pos : 0 < k ^ 2 * d := Nat.mul_pos hk2pos hd_pos
        exact
          ⟨⟨Nat.succ_le_of_lt hprod_pos, hd.2⟩,
            ⟨d, rfl⟩⟩
      · exact Nat.mul_div_right d hk2pos)
    (fun n _hn => rfl)



theorem sum_squareSmoothing_eq_sum_GSquarefree_div_sq
    (omega : Omega) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, squareSmoothing omega n) =
      ∑ d ∈ Finset.Icc 1 N, GSquarefree omega (N / d ^ 2) := by
  classical
  calc
    (∑ n ∈ Finset.Icc 1 N, squareSmoothing omega n)
        =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ Finset.Icc 1 N,
          if d ^ 2 ∣ n then gSquarefree omega (n / d ^ 2) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        unfold squareSmoothing
        have hfilter :
            squareDivisors n =
              (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ n) := by
          ext d
          rw [mem_squareDivisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro hd
            exact
              ⟨⟨hd.1, le_trans hd.2.1 (Finset.mem_Icc.mp hn).2⟩,
                hd.2.2⟩
          · intro hd
            have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd.1.1
            have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one
              (Finset.mem_Icc.mp hn).1
            have hd_sq_le_n : d ^ 2 ≤ n := Nat.le_of_dvd hn_pos hd.2
            have hd_le_sq : d ≤ d ^ 2 := by
              simpa [pow_two] using Nat.le_mul_self d
            exact
              ⟨hd.1.1, le_trans hd_le_sq hd_sq_le_n, hd.2⟩
        rw [hfilter, Finset.sum_filter]
    _ =
      ∑ d ∈ Finset.Icc 1 N,
        ∑ n ∈ Finset.Icc 1 N,
          if d ^ 2 ∣ n then gSquarefree omega (n / d ^ 2) else 0 := by
        exact Finset.sum_comm
    _ =
      ∑ d ∈ Finset.Icc 1 N, GSquarefree omega (N / d ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        exact sum_square_multiples_eq_GSquarefree omega N d
          ((Finset.mem_Icc.mp hd).1)







theorem S_eq_squareSmoothing
  (omega : Omega) (N : ℕ) :
  S omega N =
    ∑ d ∈ Finset.Icc 1 N, GSquarefree omega (N / d ^ 2) := by
  rw [S_eq_sum_squareSmoothing omega N]
  exact sum_squareSmoothing_eq_sum_GSquarefree_div_sq omega N

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianProduct.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem candidate_gaussianHessian_mul {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    candidateGaussianHessian (fun y => f y * g y) x =
      (f x • candidateGaussianHessian g x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
      (g x • candidateGaussianHessian f x + (fderiv ℝ g x).smulRight (fderiv ℝ f x)) := by
  have hdF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdG : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have he : fderiv ℝ (fun y => f y * g y) =
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    funext y
    exact fderiv_fun_mul (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  unfold candidateGaussianHessian
  rw [he]
  exact (((hf.differentiable (by norm_num) x).hasFDerivAt.smul
    (hdG.differentiable (by norm_num) x).hasFDerivAt).add
    ((hg.differentiable (by norm_num) x).hasFDerivAt.smul
      (hdF.differentiable (by norm_num) x).hasFDerivAt)).fderiv



theorem candidate_bounded_gaussian_derivatives_mul {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, ‖f x‖ ≤ A ∧ ‖fderiv ℝ f x‖ ≤ A ∧ ‖candidateGaussianHessian f x‖ ≤ A)
    (hb : ∀ x, ‖g x‖ ≤ B ∧ ‖fderiv ℝ g x‖ ≤ B ∧ ‖candidateGaussianHessian g x‖ ≤ B) :
    ∀ x, ‖f x * g x‖ ≤ 4 * A * B ∧
      ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ 4 * A * B ∧
      ‖candidateGaussianHessian (fun y => f y * g y) x‖ ≤ 4 * A * B := by
  intro x
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]
    have h := mul_le_mul (ha x).1 (hb x).1 (norm_nonneg _) hA
    nlinarith
  · rw [fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    have h1 := mul_le_mul (ha x).1 (hb x).2.1 (norm_nonneg _) hA
    have h2 := mul_le_mul (hb x).1 (ha x).2.1 (norm_nonneg _) hB
    nlinarith
  · rw [candidate_gaussianHessian_mul hf hg]
    have hnorm (a b c d : E →L[ℝ] E →L[ℝ] ℝ) :
        ‖(a + b) + (c + d)‖ ≤ (‖a‖ + ‖b‖) + (‖c‖ + ‖d‖) :=
      (norm_add_le (a + b) (c + d)).trans (add_le_add (norm_add_le a b) (norm_add_le c d))
    refine (hnorm _ _ _ _).trans ?_
    simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    have h1 := mul_le_mul (ha x).1 (hb x).2.2 (norm_nonneg (candidateGaussianHessian g x)) hA
    have h2 := mul_le_mul (ha x).2.1 (hb x).2.1 (norm_nonneg _) hA
    have h3 := mul_le_mul (hb x).1 (ha x).2.2 (norm_nonneg (candidateGaussianHessian f x)) hB
    have h4 := mul_le_mul (hb x).2.1 (ha x).2.1 (norm_nonneg _) hB
    have hscale (a : ℝ) (L : E →L[ℝ] E →L[ℝ] ℝ) : ‖a • L‖ ≤ ‖a‖ * ‖L‖ := by
      have hL0 : 0 ≤ ‖L‖ := ContinuousLinearMap.opNorm_nonneg L
      have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
      refine (a • L).opNorm_le_bound (mul_nonneg ha0 hL0) fun v ↦ ?_
      rw [ContinuousLinearMap.smul_apply]
      refine (a • L v).opNorm_le_bound
        (mul_nonneg (mul_nonneg ha0 hL0) (norm_nonneg v)) fun w ↦ ?_
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul]
      calc
        _ ≤ ‖a‖ * (‖L v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((L v).le_opNorm w) (norm_nonneg _)
        _ ≤ ‖a‖ * ((‖L‖ * ‖v‖) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    have h5 := (hscale (f x) (candidateGaussianHessian g x)).trans h1
    have h6 := (hscale (g x) (candidateGaussianHessian f x)).trans h3
    nlinarith



theorem candidate_gaussian_slepian_product_signs {m : ℕ}
    {f g : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf1 : ∀ x i, fderiv ℝ f x (Pi.single i 1) ≤ 0)
    (hg1 : ∀ x i, fderiv ℝ g x (Pi.single i 1) ≤ 0)
    (hf2 : ∀ x i j, i ≠ j → 0 ≤ candidateGaussianHessian f x (Pi.single i 1) (Pi.single j 1))
    (hg2 : ∀ x i j, i ≠ j → 0 ≤ candidateGaussianHessian g x (Pi.single i 1) (Pi.single j 1)) :
    (∀ x i, fderiv ℝ (fun y => f y * g y) x (Pi.single i 1) ≤ 0) ∧
    (∀ x i j, i ≠ j → 0 ≤ candidateGaussianHessian (fun y => f y * g y) x
      (Pi.single i 1) (Pi.single j 1)) := by
  constructor
  · intro x i
    rw [fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hf0 x) (hg1 x i))
      (mul_nonpos_of_nonneg_of_nonpos (hg0 x) (hf1 x i))
  · intro x i j hij
    rw [candidate_gaussianHessian_mul hf hg]
    exact add_nonneg
      (add_nonneg (mul_nonneg (hf0 x) (hg2 x i j hij))
        (mul_nonneg_of_nonpos_of_nonpos (hf1 x i) (hg1 x j)))
      (add_nonneg (mul_nonneg (hg0 x) (hf2 x i j hij))
        (mul_nonneg_of_nonpos_of_nonpos (hg1 x i) (hf1 x j)))


theorem candidate_fderiv_coordinate_test {m : ℕ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (i : Fin m) (x : Fin m → ℝ) :
    fderiv ℝ (fun y : Fin m → ℝ => φ (y i)) x =
      deriv φ (x i) • (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) := by
  exact ((hφ _).hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt).fderiv


theorem candidate_gaussianHessian_coordinate_test {m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i : Fin m) (x : Fin m → ℝ) :
    candidateGaussianHessian (fun y : Fin m → ℝ => φ (y i)) x =
      (deriv (deriv φ) (x i) •
        (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ)).smulRight
          (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) := by
  have hd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have he : fderiv ℝ (fun y : Fin m → ℝ => φ (y i)) =
      fun y => deriv φ (y i) • (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) :=
    funext (candidate_fderiv_coordinate_test (hφ.differentiable (by norm_num)) i)
  unfold candidateGaussianHessian
  rw [he]
  exact ((((hd.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt).smul_const
      (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ))).fderiv



theorem candidate_gaussian_coordinate_test {m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hd : ∀ x, deriv φ x ≤ 0) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖deriv φ x‖ ≤ B ∧ ‖deriv (deriv φ) x‖ ≤ B) (k : Fin m) :
    (∀ x i, fderiv ℝ (fun y : Fin m → ℝ => φ (y k)) x (Pi.single i 1) ≤ 0) ∧
    (∀ x i j, i ≠ j → 0 ≤ candidateGaussianHessian
      (fun y : Fin m → ℝ => φ (y k)) x (Pi.single i 1) (Pi.single j 1)) ∧
    (∀ x, ‖φ (x k)‖ ≤ 1 + B ∧
      ‖fderiv ℝ (fun y : Fin m → ℝ => φ (y k)) x‖ ≤ 1 + B ∧
      ‖candidateGaussianHessian (fun y : Fin m → ℝ => φ (y k)) x‖ ≤ 1 + B) := by
  classical
  let L : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    simpa [L] using norm_le_pi_norm x k
  refine ⟨?_, ?_, ?_⟩
  · intro x i
    rw [candidate_fderiv_coordinate_test (hφ.differentiable (by norm_num))]
    by_cases h : i = k
    · subst i; simpa using hd (x k)
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · intro x i j hij
    rw [candidate_gaussianHessian_coordinate_test hφ]
    by_cases h : i = k
    · subst i; simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
      linarith [h1 (x k)]
    · rw [candidate_fderiv_coordinate_test (hφ.differentiable (by norm_num)), norm_smul]
      have h := mul_le_mul (hbound (x k)).1 hL (norm_nonneg _) hB
      change ‖deriv φ (x k)‖ * ‖L‖ ≤ _
      nlinarith
    · rw [candidate_gaussianHessian_coordinate_test hφ,
        ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      have hl0 := norm_nonneg L
      have h := mul_le_mul (hbound (x k)).2 hL hl0 hB
      simp only [mul_one] at h
      have h' := mul_le_mul h hL hl0 hB
      change (‖deriv (deriv φ) (x k)‖ * ‖L‖) * ‖L‖ ≤ _
      nlinarith



theorem candidate_gaussian_product_test {m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hd : ∀ x, deriv φ x ≤ 0) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖deriv φ x‖ ≤ B ∧ ‖deriv (deriv φ) x‖ ≤ B)
    (s : Finset (Fin m)) :
    (∀ x i, fderiv ℝ (fun y : Fin m → ℝ => ∏ k ∈ s, φ (y k)) x (Pi.single i 1) ≤ 0) ∧
    (∀ x i j, i ≠ j → 0 ≤ candidateGaussianHessian
      (fun y : Fin m → ℝ => ∏ k ∈ s, φ (y k)) x (Pi.single i 1) (Pi.single j 1)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖∏ k ∈ s, φ (x k)‖ ≤ C ∧
      ‖fderiv ℝ (fun y : Fin m → ℝ => ∏ k ∈ s, φ (y k)) x‖ ≤ C ∧
      ‖candidateGaussianHessian (fun y : Fin m → ℝ => ∏ k ∈ s, φ (y k)) x‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_, 1, zero_le_one, ?_⟩ <;>
        simp [candidateGaussianHessian] <;>
        exact (norm_zero (E := (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ)).trans_le zero_le_one
  | @insert k s hk ih =>
      rcases ih with ⟨ih1, ih2, C, hC, hbC⟩
      have hkcont : ContDiff ℝ 2 (fun y : Fin m → ℝ => φ (y k)) := by fun_prop
      have hscont : ContDiff ℝ 2 (fun y : Fin m → ℝ => ∏ j ∈ s, φ (y j)) := by fun_prop
      have hs0 (x : Fin m → ℝ) : 0 ≤ ∏ j ∈ s, φ (x j) :=
        Finset.prod_nonneg fun j _ => h0 _
      obtain ⟨hk1, hk2, hkb⟩ := candidate_gaussian_coordinate_test hφ h0 h1 hd hB hbound k
      obtain ⟨hh1, hh2⟩ := candidate_gaussian_slepian_product_signs hkcont hscont
        (fun x => h0 (x k)) hs0 hk1 ih1 hk2 ih2
      simp only [Finset.prod_insert hk]
      refine ⟨hh1, hh2, 4 * (1 + B) * C, mul_nonneg (by positivity) hC, ?_⟩
      exact candidate_bounded_gaussian_derivatives_mul hkcont hscont (by positivity) hC hkb hbC

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/NormalizedEnergy.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520


















noncomputable def smoothEnergy (omega : Omega) (y : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), |ΨReal omega z y| ^ 2 / z ^ 2




theorem integrableOn_smoothEnergy_integrand (omega : Omega) (y : ℕ) :
    IntegrableOn (fun z : ℝ ↦ |ΨReal omega z y| ^ 2 / z ^ 2)
      (Ioi (0 : ℝ)) :=
  integrableOn_ΨReal_sq_div_sq omega y


theorem smoothEnergy_nonneg (omega : Omega) (y : ℕ) :
    0 ≤ smoothEnergy omega y := by
  unfold smoothEnergy
  exact integral_nonneg fun z ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)


theorem smoothEnergy_eq_of_eq_on_primesBelow
    {omega omega' : Omega} {y : ℕ}
    (h : ∀ p ∈ (y + 1).primesBelow, omega p = omega' p) :
    smoothEnergy omega y = smoothEnergy omega' y := by
  have hΨ (n : ℕ) : Ψ omega n y = Ψ omega' n y := by
    rw [Ψ_eq_sum_squarefreeSmoothSets, Ψ_eq_sum_squarefreeSmoothSets]
    apply Finset.sum_congr rfl
    intro S hS
    unfold freshCharacter
    apply Finset.prod_congr rfl
    intro p hp
    have hpold : p ∈ (y + 1).primesBelow :=
      (mem_squarefreeSmoothSets.mp hS).1 hp
    unfold ε
    rw [h p hpold]
  unfold smoothEnergy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _hz
  change |Ψ omega ⌊z⌋₊ y| ^ 2 / z ^ 2 =
    |Ψ omega' ⌊z⌋₊ y| ^ 2 / z ^ 2
  rw [hΨ]


theorem stronglyMeasurable_smoothEnergy (y : ℕ) :
    StronglyMeasurable[Filtration.piFinset ((y + 1).primesBelow)]
      (fun omega : Omega ↦ smoothEnergy omega y) := by
  classical
  let s : Finset ℕ := (y + 1).primesBelow
  let base : Omega := fun _ ↦ false
  let G : (s → Bool) → ℝ := fun eta ↦
    smoothEnergy (Function.updateFinset base s eta) y
  have hG : StronglyMeasurable G :=
    (measurable_of_finite G).stronglyMeasurable
  have hcomp : StronglyMeasurable[Filtration.piFinset s]
      (fun omega : Omega ↦ G (s.restrict omega)) :=
    hG.comp_measurable (measurable_restrict_piFinset s)
  have heq : (fun omega : Omega ↦ smoothEnergy omega y) =
      fun omega : Omega ↦ G (s.restrict omega) := by
    funext omega
    change smoothEnergy omega y =
      smoothEnergy (Function.updateFinset base s (s.restrict omega)) y
    apply smoothEnergy_eq_of_eq_on_primesBelow
    intro p hp
    change p ∈ s at hp
    simp [Function.updateFinset, hp]
  change StronglyMeasurable[Filtration.piFinset s]
    (fun omega : Omega ↦ smoothEnergy omega y)
  rw [heq]
  exact hcomp


theorem integrable_smoothEnergy (y : ℕ) :
    Integrable (fun omega : Omega ↦ smoothEnergy omega y) μ :=
  integrable_of_stronglyMeasurable_piFinset
    (stronglyMeasurable_smoothEnergy y)








noncomputable def caichNormalizedEnergy
    (ell K y₀ y : ℕ) (omega : Omega) : ℝ :=
  (2 * Real.pi) *
    Real.exp
      (-Real.log (Real.log (y : ℝ) / Real.log (y₀ : ℝ)) /
        ((ell : ℝ) ^ K)) *
    (smoothEnergy omega y / Real.log (y : ℝ))




theorem caichNormalizedEnergy_nonneg
    {ell K y₀ y : ℕ} (hy : 1 < y) (omega : Omega) :
    0 ≤ caichNormalizedEnergy ell K y₀ y omega := by
  unfold caichNormalizedEnergy
  have hlogy : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  exact mul_nonneg
    (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (div_nonneg (smoothEnergy_nonneg omega y) hlogy.le)





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ConcreteThinBlock.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520


















structure ConcreteThinBlockSchedule where
  
  J : ℕ → ℕ
  
  y : ℕ → ℕ → ℕ
  
  y_monotone : ∀ ell, Monotone (y ell)
  
  two_le_y : ∀ ell j, 2 ≤ y ell j
  
  I : ℕ → ℕ → Omega → ℝ
  
  I_nonneg : ∀ ell j old, 0 ≤ I ell j old
  
  Cparseval : ℝ
  Cparseval_nonneg : 0 ≤ Cparseval
  
  Crecip : ℝ
  Crecip_nonneg : 0 ≤ Crecip
  
  parseval_le : ∀ ell, 1 ≤ ell →
    ∀ j, 1 ≤ j → j ≤ J ell → ∀ old,
      (∫ z in Ioi (0 : ℝ),
          |ΨReal old z (y ell (j - 1))| ^ 2 / z ^ 2) /
          Real.log (y ell j : ℝ) ≤
        Cparseval * I ell (j - 1) old
  
  reciprocal_le : ∀ ell, 1 ≤ ell →
    ∀ j, 1 ≤ j → j ≤ J ell →
      freshReciprocalSum (y ell (j - 1)) (y ell j) ≤ Crecip / ell

namespace ConcreteThinBlockSchedule


abbrev leftEndpoint (s : ConcreteThinBlockSchedule) (ell j : ℕ) : ℕ :=
  s.y ell (j - 1)

abbrev rightEndpoint (s : ConcreteThinBlockSchedule) (ell j : ℕ) : ℕ :=
  s.y ell j









noncomputable def toThinBlockData (s : ConcreteThinBlockSchedule) :
    ThinBlockData Omega where
  J := s.J
  filtration ell j :=
    Filtration.piFinset ((s.y ell j + 1).primesBelow)
  filtration_le _ell _j := Filtration.piFinset.le _
  U ell j := realSmoothBlockEnergy
    (s.leftEndpoint ell j) (s.rightEndpoint ell j)
  I := s.I

@[simp] theorem toThinBlockData_J (s : ConcreteThinBlockSchedule) :
    s.toThinBlockData.J = s.J := rfl

@[simp] theorem toThinBlockData_filtration (s : ConcreteThinBlockSchedule)
    (ell j : ℕ) :
    s.toThinBlockData.filtration ell j =
      Filtration.piFinset ((s.y ell j + 1).primesBelow) := rfl

@[simp] theorem toThinBlockData_U (s : ConcreteThinBlockSchedule)
    (ell j : ℕ) :
    s.toThinBlockData.U ell j = realSmoothBlockEnergy
      (s.leftEndpoint ell j) (s.rightEndpoint ell j) := rfl

@[simp] theorem toThinBlockData_I (s : ConcreteThinBlockSchedule) :
    s.toThinBlockData.I = s.I := rfl


end ConcreteThinBlockSchedule

end Problem520
end Erdos

end
