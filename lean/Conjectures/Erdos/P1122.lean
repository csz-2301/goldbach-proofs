import Mathlib
import Conjectures.Erdos.P1201

-- The short interval application follows Qiyuan Gu 2026, Almost everywhere
-- monotone additive functions and Erdős Problem 1122.

namespace P1122

open Finset Filter
open scoped Classical Topology

noncomputable section

def HasDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℕ => (((range X).filter (· ∈ A)).card : ℝ) / X)
    atTop (𝓝 d)

def additiveOn (P : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (· ∈ P), a p

def primeMeanOn (P : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, a p / (p : ℝ)

def primeVarianceOn (P : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (a p)^2 / (p : ℝ)

def truncatedAdditive (X : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  additiveOn (Nat.primesLE X) a

def primeMean (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  primeMeanOn (Nat.primesLE X) a

def primeVariance (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  primeVarianceOn (Nat.primesLE X) a

def shortAverage (H : ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (H : ℝ)) * ∑ h ∈ range H, z (n + (h + 1))

@[simp] theorem additiveOn_zero (P : Finset ℕ) (a : ℕ → ℝ) :
    additiveOn P a 0 = 0 := by simp [additiveOn]

@[simp] theorem additiveOn_one (P : Finset ℕ) (a : ℕ → ℝ) :
    additiveOn P a 1 = 0 := by simp [additiveOn]

theorem additiveOn_coprime (P : Finset ℕ) (a : ℕ → ℝ) {m n : ℕ}
    (hcop : m.Coprime n) :
    additiveOn P a (m*n) = additiveOn P a m + additiveOn P a n := by
  classical
  unfold additiveOn
  rw [hcop.primeFactors_mul, filter_union,
    sum_union (hcop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _))]

theorem additiveOn_eq_sum_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    additiveOn P a n = ∑ p ∈ P.filter (· ∣ n), a p := by
  classical
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.2,h.1.2.1⟩, fun h => ⟨⟨hP p h.1,h.2,hn.ne'⟩,h.1⟩⟩

theorem additiveOn_partition (P : Finset ℕ) (s : ℕ → Prop) [DecidablePred s]
    (a : ℕ → ℝ) (n : ℕ) :
    additiveOn (P.filter s) a n + additiveOn (P.filter fun p => ¬s p) a n =
      additiveOn P a n := by
  classical
  have hfilter (r : ℕ → Prop) [DecidablePred r] :
      n.primeFactors.filter (· ∈ P.filter r) =
        (n.primeFactors.filter (· ∈ P)).filter r := by
    ext q
    simp only [mem_filter]
    tauto
  unfold additiveOn
  rw [hfilter s,hfilter (fun p => ¬s p)]
  exact sum_filter_add_sum_filter_not (n.primeFactors.filter (· ∈ P)) s a

theorem shortAverage_add (H : ℕ) (z w : ℕ → ℝ) (n : ℕ) :
    shortAverage H (fun m => z m + w m) n =
      shortAverage H z n + shortAverage H w n := by
  simp only [shortAverage, sum_add_distrib, mul_add]

theorem primeVarianceOn_nonneg (P : Finset ℕ) (a : ℕ → ℝ) :
    0 ≤ primeVarianceOn P a :=
  sum_nonneg (fun _ _ => by positivity)

theorem primeVarianceOn_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) (a : ℕ → ℝ) :
    primeVarianceOn P a ≤ primeVarianceOn Q a :=
  sum_le_sum_of_subset_of_nonneg hPQ (fun _ _ _ => by positivity)

namespace PrimeSums

open OAI.JointDickman OAI.TwoPointCorrelations

theorem chebyshev :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x :=
  chebyshevPrimeCountingInput

theorem weighted_mertens {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |(∑ p ∈ mrtPrimeBand x y, Real.log (p : ℝ) / p) -
      (Real.log y - Real.log x)| ≤ 2 * halaszMertensConstant :=
  halasz_prime_band_mertens hx hxy

theorem reciprocal_mertens :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ p ∈ largePrimeSet y x, 1 / (p : ℝ)) -
        (Real.log (Real.log y) - Real.log (Real.log x))| ≤
        C / Real.log y + C / Real.log x :=
  prime_interval_mertens_error primeReciprocalMertensInput

theorem reciprocal_power_tail {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun x : ℝ => ∑ p ∈ largePrimeSet x (x^c), 1 / (p : ℝ))
      atTop (𝓝 (-Real.log c)) :=
  largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1

end PrimeSums

namespace SmallPrimes

open OAI.TwoPointCorrelations

private def divisorIndicator (p n : ℕ) : ℝ :=
  if p ∣ n then 1 else 0

private def centeredWindow (H p n : ℕ) : ℝ :=
  (∑ h ∈ range H, divisorIndicator p (n+(h+1)))/(H:ℝ) - 1/(p:ℝ)

private theorem sum_shift_discrepancy (L p h : ℕ) (hp : 0 < p) :
    |(∑ n ∈ range L, divisorIndicator p (n+h)) - (L:ℝ)/p| ≤ 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  convert residueCount_discrepancy (h : ZMod p) 0 L using 2
  simp only [residueCount, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [divisorIndicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  rw [add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private theorem sum_two_shifts_discrepancy (L p q h k : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) :
    |(∑ n ∈ range L, divisorIndicator p (n+h) * divisorIndicator q (n+k)) -
      (L:ℝ)/(p*q)| ≤ 1 := by
  let a := p - Nat.mod h p
  let b := q - Nat.mod k q
  have ha : a+h ≡ 0 [MOD p] := by
    have hh := (Nat.ModEq.refl a).add (Nat.mod_modEq h p).symm
    have he : a + Nat.mod h p = p := Nat.sub_add_cancel (Nat.mod_lt h hp).le
    change a+h ≡ a+Nat.mod h p [MOD p] at hh
    rw [he] at hh
    exact hh.trans Nat.modulus_modEq_zero
  have hb : b+k ≡ 0 [MOD q] := by
    have hh := (Nat.ModEq.refl b).add (Nat.mod_modEq k q).symm
    have he : b + Nat.mod k q = q := Nat.sub_add_cancel (Nat.mod_lt k hq).le
    change b+k ≡ b+Nat.mod k q [MOD q] at hh
    rw [he] at hh
    exact hh.trans Nat.modulus_modEq_zero
  let r := (Nat.chineseRemainder hpq a b).val
  have hr := (Nat.chineseRemainder hpq a b).property
  let : NeZero (p*q) := ⟨(Nat.mul_pos hp hq).ne'⟩
  have hcount : (∑ n ∈ range L, divisorIndicator p (n+h) * divisorIndicator q (n+k)) =
      (residueCount (0 : ZMod (p*q)) L (r : ZMod (p*q)) : ℝ) := by
    simp only [residueCount,Nat.cast_sum,zero_add]
    apply sum_congr rfl
    intro n _
    have h₁ : p ∣ n+h ↔ n ≡ a [MOD p] :=
      ⟨fun hd => Nat.ModEq.add_right_cancel' h
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans ha.symm),
        fun hd => Nat.modEq_zero_iff_dvd.mp ((hd.add_right h).trans ha)⟩
    have h₂ : q ∣ n+k ↔ n ≡ b [MOD q] :=
      ⟨fun hd => Nat.ModEq.add_right_cancel' k
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans hb.symm),
        fun hd => Nat.modEq_zero_iff_dvd.mp ((hd.add_right k).trans hb)⟩
    have h₃ : ((n : ZMod (p*q)) = (r : ZMod (p*q))) ↔
        (p ∣ n+h ∧ q ∣ n+k) := by
      rw [ZMod.natCast_eq_natCast_iff, h₁, h₂]
      constructor
      · intro hn
        exact ⟨(hn.of_dvd (dvd_mul_right p q)).trans hr.1,
          (hn.of_dvd (dvd_mul_left q p)).trans hr.2⟩
      · intro hn
        exact Nat.chineseRemainder_modEq_unique hpq
          hn.1 hn.2
    simp only [divisorIndicator,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,h₃]
    split_ifs <;> simp_all
  rw [hcount]
  simpa only [Nat.cast_mul] using residueCount_discrepancy (0 : ZMod (p*q)) (r : ZMod (p*q)) L

private theorem centeredWindow_abs {H p n : ℕ} (hH : 0 < H) (hp : 0 < p) :
    |centeredWindow H p n| ≤ 1/(H:ℝ) := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have h := sum_shift_discrepancy H p (n+1) hp
  simp_rw [show ∀ j : ℕ, j+(n+1) = n+(j+1) by intro j; omega] at h
  unfold centeredWindow
  rw [show (1/(p:ℝ)) = ((H:ℝ)/p)/H by field_simp, ← sub_div, abs_div,
    abs_of_pos hHr]
  exact div_le_div_of_nonneg_right h hHr.le

private theorem centeredWindow_diag {H p : ℕ} (hH : 0 < H) (hp : 0 < p) (L : ℕ) :
    (∑ n ∈ range L, (centeredWindow H p n)^2) ≤ 2*(L:ℝ)/(H*p)+1 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  let count n := ∑ h ∈ range H, divisorIndicator p (n+(h+1))
  have hcount (n : ℕ) : 0 ≤ count n := sum_nonneg (fun _ _ => by
    unfold divisorIndicator
    split_ifs <;> norm_num)
  have hm : (∑ n ∈ range L, count n) ≤ (H:ℝ)*((L:ℝ)/p+1) := by
    unfold count
    rw [sum_comm]
    calc
      _ ≤ ∑ _h ∈ range H, ((L:ℝ)/p+1) := sum_le_sum fun h _ =>
        by linarith [(abs_le.mp (sum_shift_discrepancy L p (h+1) hp)).2]
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have he (n : ℕ) :
      |centeredWindow H p n| ≤ count n/H+1/(p:ℝ) := by
    exact (abs_sub _ _).trans_eq (by
      change |count n/H| + |1/(p:ℝ)| = _
      rw [abs_of_nonneg (div_nonneg (hcount n) hHr.le), abs_of_nonneg (by positivity)])
  calc
    _ ≤ ∑ n ∈ range L, (1/(H:ℝ))*(count n/H+1/(p:ℝ)) := by
      apply sum_le_sum
      intro n _
      rw [← sq_abs]
      simpa only [pow_two] using mul_le_mul (centeredWindow_abs hH hp) (he n)
        (abs_nonneg _) (by positivity)
    _ = (1/(H:ℝ))*((∑ n ∈ range L,count n)/H+(L:ℝ)/p) := by
      rw [← mul_sum, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ (1/(H:ℝ))*(((H:ℝ)*((L:ℝ)/p+1))/H+(L:ℝ)/p) := by
      gcongr
    _ = 2*(L:ℝ)/(H*p)+1/H := by field_simp; ring
    _ ≤ _ := by
      have h₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
      linarith [(div_le_one hHr).mpr h₁]

private theorem sum_centered_product (S : Finset ℕ) (f g : ℕ → ℝ) (u v : ℝ) :
    (∑ n ∈ S, (f n-u)*(g n-v)) =
      (∑ n ∈ S, f n*g n)-u*(∑ n ∈ S, g n)-
        ((∑ n ∈ S, f n)*v-(S.card:ℝ)*(u*v)) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,sum_mul,mul_sum,sum_const,nsmul_eq_mul]

private theorem centered_product_algebra {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (F G J M : ℝ) :
    J-(1/p)*G-(F*(1/q)-M*((1/p)*(1/q))) =
      (J-M/(p*q))-(F-M/p)/q-(G-M/q)/p := by
  field_simp [hp.ne',hq.ne']
  ring

private theorem abs_div_le_one_of_one_le {u v : ℝ} (hu : |u| ≤ 1) (hv : 1 ≤ v) :
    |u/v| ≤ 1 := by
  have hv' : 0 < v := zero_lt_one.trans_le hv
  rw [abs_div, abs_of_pos hv']
  exact (div_le_one hv').mpr (hu.trans hv)

private theorem abs_sub_sub_le_three {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |u-v-w| ≤ 3 := by
  calc
    _ ≤ |u-v|+|w| := abs_sub (u-v) w
    _ ≤ (|u|+|v|)+|w| := add_le_add (abs_sub u v) le_rfl
    _ ≤ 3 := by linarith only [hu,hv,hw]

private theorem sum_centered_product_le (S : Finset ℕ) (f g : ℕ → ℝ)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf : |(∑ n ∈ S, f n) - (S.card:ℝ)/p| ≤ 1)
    (hg : |(∑ n ∈ S, g n) - (S.card:ℝ)/q| ≤ 1)
    (hfg : |(∑ n ∈ S, f n*g n) - (S.card:ℝ)/(p*q)| ≤ 1) :
    |∑ n ∈ S, (f n-1/p)*(g n-1/q)| ≤ 3 := by
  have hpR : 0 < p := zero_lt_one.trans_le hp
  have hqR : 0 < q := zero_lt_one.trans_le hq
  rw [sum_centered_product S f g (1/p) (1/q), centered_product_algebra hpR hqR]
  exact abs_sub_sub_le_three hfg (abs_div_le_one_of_one_le hf hq) (abs_div_le_one_of_one_le hg hp)

private theorem centered_shift_product {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p.Coprime q) (L h k : ℕ) :
    |∑ n ∈ range L, (divisorIndicator p (n+h)-1/(p:ℝ)) *
      (divisorIndicator q (n+k)-1/(q:ℝ))| ≤ 3 := by
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply sum_centered_product_le (range L) (fun n => divisorIndicator p (n+h))
    (fun n => divisorIndicator q (n+k)) hp₁ hq₁ <;> simp only [card_range]
  · exact sum_shift_discrepancy L p h hp
  · exact sum_shift_discrepancy L q k hq
  · exact sum_two_shifts_discrepancy L p q h k hp hq hpq

set_option maxHeartbeats 400000 in
private theorem centeredWindow_offDiag {H p q : ℕ}
    (hH : 0 < H) (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) (L : ℕ) :
    |∑ n ∈ range L, centeredWindow H p n * centeredWindow H q n| ≤ 3 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  let v (p n h : ℕ) := divisorIndicator p (n+(h+1))-1/(p:ℝ)
  have hw (p n : ℕ) : centeredWindow H p n = (∑ h ∈ range H, v p n h)/H := by
    simp only [centeredWindow,v,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have hid : (∑ n ∈ range L, centeredWindow H p n * centeredWindow H q n) =
      (∑ h ∈ range H, ∑ k ∈ range H, ∑ n ∈ range L, v p n h * v q n k)/(H:ℝ)^2 := by
    simp_rw [hw, div_mul_div_comm, sum_mul_sum, ← sum_div, ← pow_two]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [hid, abs_div, abs_of_nonneg (sq_nonneg (H:ℝ))]
  apply (div_le_iff₀ (sq_pos_of_pos hHr)).mpr
  calc
    _ ≤ ∑ h ∈ range H, ∑ k ∈ range H,
      |∑ n ∈ range L, v p n h * v q n k| := by
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _h ∈ range H, ∑ _k ∈ range H, (3:ℝ) := by
      exact sum_le_sum fun h _ => sum_le_sum fun k _ =>
        centered_shift_product hp hq hpq L (h+1) (k+1)
    _ = _ := by simp; ring

theorem variance_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ p ∈ P, |a p| ≤ K)
    {H X : ℕ} (hH : 0 < H) :
    (∑ n ∈ Icc H X, (shortAverage H (additiveOn P a) n-primeMeanOn P a)^2) ≤
      2*(X+1:ℝ)/(H:ℝ)*primeVarianceOn P a + 3*K^2*(P.card:ℝ)^2 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  let B (n : ℕ) := ∑ p ∈ P, a p * centeredWindow H p n
  have hB (n : ℕ) : shortAverage H (additiveOn P a) n-primeMeanOn P a = B n := by
    have hz (h : ℕ) : additiveOn P a (n+(h+1)) =
        ∑ p ∈ P, a p * divisorIndicator p (n+(h+1)) := by
      rw [additiveOn_eq_sum_dvd hP a (by omega),sum_filter]
      exact sum_congr rfl (fun p _ => by unfold divisorIndicator; split_ifs <;> simp)
    simp_rw [shortAverage,hz,primeMeanOn,B,centeredWindow,mul_sub,
      sum_sub_distrib,mul_sum]
    rw [sum_comm (s := range H)]
    apply congrArg₂ (· - ·)
    · apply sum_congr rfl
      intro p _
      rw [← mul_sum, ← mul_sum]
      ring
    · apply sum_congr rfl
      intro p _
      ring
  calc
    _ = ∑ n ∈ Icc H X, (B n)^2 := by simp_rw [hB]
    _ ≤ ∑ n ∈ range (X+1), (B n)^2 := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
        (fun _ _ _ => sq_nonneg _)
    _ = ∑ p ∈ P, ∑ q ∈ P, a p*a q *
        ∑ n ∈ range (X+1), centeredWindow H p n * centeredWindow H q n := by
      unfold B
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm (s := range (X+1))]
      apply sum_congr rfl
      intro p _
      rw [sum_comm (s := range (X+1))]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((if p=q then 2*(X+1:ℝ)/(H:ℝ)*(a p)^2/p else 0)+3*K^2) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases he : p=q
      · subst q
        rw [ite_eq_left rfl, ← pow_two]
        simp_rw [← pow_two]
        have hh := mul_le_mul_of_nonneg_left (centeredWindow_diag hH (hP p hp).pos (X+1))
          (sq_nonneg (a p))
        have ha₂ := pow_le_pow_left₀ (abs_nonneg (a p)) (ha p hp) 2
        rw [sq_abs] at ha₂
        push_cast at hh
        have hid : (a p)^2*(2*(X+1:ℝ)/(H*p)+1) =
            2*(X+1:ℝ)/H*(a p)^2/p+(a p)^2 := by ring
        rw [hid] at hh
        nlinarith only [hh,ha₂,sq_nonneg K]
      · rw [ite_eq_right he,zero_add]
        have hcop := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr he
        have hh := centeredWindow_offDiag hH (hP p hp).pos (hP q hq).pos hcop (X+1)
        calc
          _ ≤ |a p*a q*∑ n ∈ range (X+1), centeredWindow H p n * centeredWindow H q n| :=
            le_abs_self _
          _ ≤ _ := by
            rw [abs_mul,abs_mul]
            simpa only [pow_two,mul_comm (K*K) (3:ℝ)] using
              mul_le_mul (mul_le_mul (ha p hp) (ha q hq) (abs_nonneg _) hK) hh
                (abs_nonneg _) (by positivity : 0 ≤ K*K)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, sum_ite_mem, inter_self, sum_const,
        nsmul_eq_mul, primeVarianceOn]
      rw [mul_sum]
      simp_rw [mul_div_assoc (2*(X+1:ℝ)/(H:ℝ))]
      ring

private def band (X : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter fun p => (p:ℝ) ≤ (X:ℝ)^(1/4:ℝ)

private theorem small_eventual {K V ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    {H : ℕ} (hH : 0 < H) (hsize : 8*V ≤ ε*(H:ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ Nat.primesLE X, |a p| ≤ K) →
      primeVariance X a ≤ V →
      (1/(X:ℝ))*(∑ n ∈ Icc H X,
        (shortAverage H (additiveOn (band X) a) n-primeMeanOn (band X) a)^2) < ε := by
  have htail : Tendsto (fun X : ℕ => 3*K^2*(X:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
        tendsto_natCast_atTop_atTop).const_mul (3*K^2)
  filter_upwards [htail.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity)),
    eventually_gt_atTop (0:ℕ)] with X htailX hX
  intro a ha hv
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hsub : band X ⊆ Nat.primesLE X := filter_subset _ _
  have hP (p : ℕ) (hp : p ∈ band X) : p.Prime := (Nat.mem_primesLE.mp (hsub hp)).2
  have hv' := (primeVarianceOn_mono hsub a).trans hv
  have hcard : ((band X).card:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
    have hc : (band X).card ≤ ⌊(X:ℝ)^(1/4:ℝ)⌋₊ := by
      calc
        _ ≤ (Icc 1 ⌊(X:ℝ)^(1/4:ℝ)⌋₊).card := card_le_card fun p hp =>
          mem_Icc.mpr ⟨(hP p hp).pos, Nat.le_floor (mem_filter.mp hp).2⟩
        _ = _ := by simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hcardSq : ((band X).card:ℝ)^2 ≤ (X:ℝ)^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hXr.le]
    norm_num
  have hdiag : (2*(X+1:ℝ)/(H:ℝ)*primeVarianceOn (band X) a)/(X:ℝ) ≤ ε/2 := by
    calc
      _ ≤ (4*(X:ℝ)/(H:ℝ)*V)/(X:ℝ) := by
        apply div_le_div_of_nonneg_right _ hXr.le
        exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hX1]) hHr.le)
          hv' (primeVarianceOn_nonneg _ _) (by positivity)
      _ = 4*V/(H:ℝ) := by field_simp
      _ ≤ _ := (div_le_iff₀ hHr).mpr (by linarith only [hsize])
  have hoff : (3*K^2*((band X).card:ℝ)^2)/(X:ℝ) < ε/2 := by
    calc
      _ ≤ (3*K^2*(X:ℝ)^(1/2:ℝ))/(X:ℝ) := by gcongr
      _ = 3*K^2*(X:ℝ)^(-(1/2:ℝ)) := by
        rw [div_eq_iff hXr.ne']
        have hpow : (X:ℝ)^(1/2:ℝ) = (X:ℝ)^(-(1/2:ℝ))*(X:ℝ) := by
          calc
            _ = (X:ℝ)^(-(1/2:ℝ)+1) := by congr 1; norm_num
            _ = (X:ℝ)^(-(1/2:ℝ))*(X:ℝ)^(1:ℝ) := Real.rpow_add hXr _ _
            _ = _ := by rw [Real.rpow_one]
        rw [hpow, ← mul_assoc]
      _ < _ := htailX
  simp only [one_div_mul_eq_div]
  calc
    _ ≤ (2*(X+1:ℝ)/(H:ℝ)*primeVarianceOn (band X) a +
        3*K^2*((band X).card:ℝ)^2)/(X:ℝ) :=
      div_le_div_of_nonneg_right (variance_bound (band X) hP a hK
        (fun p hp => ha p (hsub hp)) hH) hXr.le
    _ < ε := by rw [add_div]; linarith only [hdiag, hoff]

end SmallPrimes

namespace LargePrimes

def phase (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else Complex.exp ((↑(t * additiveOn P a n) : ℂ) * Complex.I),
    by simp⟩

theorem phase_norm (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ‖phase P a t n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp
  · change ‖(if n = 0 then 0 else
        Complex.exp ((↑(t * additiveOn P a n) : ℂ) * Complex.I))‖ ≤ 1
    simp [hn, Complex.norm_exp, Complex.mul_re]

theorem phase_multiplicative (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (phase P a t).IsMultiplicative := by
  constructor
  · change (if (1 : ℕ) = 0 then 0 else
        Complex.exp ((↑(t * additiveOn P a 1) : ℂ) * Complex.I)) = 1
    simp
  · intro m n hcop
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hn : n = 0
    · subst n
      simp
    change (if m*n = 0 then 0 else
      Complex.exp ((↑(t * additiveOn P a (m*n)) : ℂ) * Complex.I)) = _
    rw [ite_eq_right (mul_ne_zero hm hn), additiveOn_coprime P a hcop, mul_add,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    change _ = (if m = 0 then 0 else
      Complex.exp ((↑(t * additiveOn P a m) : ℂ) * Complex.I)) *
      (if n = 0 then 0 else Complex.exp ((↑(t * additiveOn P a n) : ℂ) * Complex.I))
    rw [ite_eq_right hm, ite_eq_right hn]

theorem phase_prime_pow_of_notMem {P : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hpP : p ∉ P) (a : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    phase P a t (p^k) = 1 := by
  change (if p^k = 0 then 0 else
      Complex.exp ((↑(t * additiveOn P a (p^k)) : ℂ) * Complex.I)) = 1
  rw [ite_eq_right (pow_ne_zero k hp.ne_zero)]
  by_cases hk : k = 0
  · subst k
    simp
  · have hz : additiveOn P a (p^k) = 0 := by
      unfold additiveOn
      rw [Nat.primeFactors_prime_pow hk hp, filter_singleton, ite_eq_right hpP, sum_empty]
    simp [hz]

open OAI.JointDickman OAI.TwoPointCorrelations
open MeasureTheory

private theorem empty_weight (f : ArithmeticFunction ℂ) :
    finiteWeightedCoefficient f ∅ (fun _ => 1) = f := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp [finiteWeightedCoefficient, finitePrimeWeight, hn]

private theorem cofactor_away {A H α β : ℝ}
    (hA : 0 < A) (hH : 2 ≤ H) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1/12) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ x^(1/4:ℝ) → f (p^k) = 1) →
      ∀ k ∈ auxiliaryLogBins H α β N, ∀ t : ℝ, U ≤ |t| → |t| ≤ N →
        ‖mrtCofactorPolynomial (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
          f N (mrtPrimeLogLower H k) t‖ ≤ ε := by
  have hc : 0 < α/4 := by positivity
  have hc1 : α/4 ≤ 1 := by linarith
  obtain ⟨U,K,hU,_,hbound⟩ :=
    finite_weight_count_window_away_zero hc hc1 ∅ (by simp) hε
  refine ⟨U,hU,?_⟩
  have hdiv : Tendsto (fun N : ℕ => (N:ℝ)/A) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hA
  have hcut := (eventually_scaled_power_lt (show α/4 < α by linarith)
    (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1)).filter_mono
      tendsto_natCast_atTop_atTop
  have hscale := (eventually_scaled_power_lt (show α/4 < (1/4:ℝ) by linarith)
    (by norm_num : (0:ℝ)<2) hA).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hcut,hscale,auxiliary_cofactor_floor_scales,
    auxiliary_range_scales 1 hα (show β<1 by linarith),
    hdiv.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with
    N hcut hscale hfloor hrange hdiv1 hKroot hN
  intro x hx f hf hfb hlocal k hk t htlo hthi
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hend := auxiliary_log_bins_endpoints (show 1≤H by linarith)
    (show 0≤β by linarith) hn1 hk
  have ha := (hrange _ hend.1 hend.2).2.1
  have haQuarter : mrtPrimeLogLower H k ≤ (N:ℝ)^(1/4:ℝ) := hend.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨hm,hnorm,hnupper⟩ := hfloor _ ha haQuarter
  have hmK : K ≤ ⌊(N:ℝ)/mrtPrimeLogLower H k⌋₊ := by exact_mod_cast hKroot.trans hm
  have hcupper : (⌊(2*N:ℝ)/mrtPrimeLogLower H k⌋₊:ℝ)^(α/4) ≤ (2*(N:ℝ))^(α/4) :=
    Real.rpow_le_rpow (by positivity) hnupper hc.le
  have hrootx : ((N:ℝ)/A)^(1/4:ℝ) ≤ x^(1/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) hx (by norm_num)
  rw [← empty_weight f]
  apply hbound N (mrtPrimeLogLower H k) ha hmK f hf hfb
    ?_ ?_ _ ?_ (disjoint_empty_left _) (fun _ => 1) (by simp) t htlo (hthi.trans hnorm)
  · intro p k hp hpc _
    exact hlocal p k hp (hpc.trans (hcupper.trans (hscale.le.trans hrootx)))
  · intro D hD n _
    have hDe : D = ∅ := by simpa using hD
    simp [hDe]
  · intro p hp
    have hb := mrtPrimeBand_bounds (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hn.le β) hp
    refine ⟨mrtPrimeBand_prime hp, ?_, ?_⟩
    · exact hcupper.trans_lt ((show (2*(N:ℝ))^(α/4)<(N:ℝ)^α by simpa using hcut).trans hb.1)
    · exact hb.2.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : β≤1/2)).trans hm)

private theorem exceptional_energy (P₀ Q₀ : ℝ)
    (hP : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ : 1 ≤ Real.log Q₀)
    (hRes : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12))
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
      let B := canonicalMellinBands P₀ Q₀ (1/12)
      let J := mellinBandCount Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ x^(1/4:ℝ) → f (p^k) = 1) →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Ioc (-(N:ℝ)) N →
      S ⊆ mrtNoSmallBand B.bins (B.polynomial f) B.threshold J →
      (∀ t ∈ S, U ≤ |t|) →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ ε := by
  let H := max 2 (90112*Real.exp 1/ε)
  have hH : 2 ≤ H := le_max_left _ _
  have hHpos : 0 < H := by linarith
  have hwidth : 22528*Real.exp 1/H ≤ ε/4 := by
    apply (div_le_iff₀ hHpos).mpr
    have hh := (div_le_iff₀ hε).mp (show 90112*Real.exp 1/ε ≤ H from le_max_right _ _)
    nlinarith only [hh]
  obtain ⟨α,β,hα,hαβ,hβ,hdensity⟩ :=
    exists_auxiliary_power_band (show 0<ε/(192*Real.exp 1) by positivity)
      (by norm_num : (0:ℝ)<1/12)
  obtain ⟨D,hD,henergy⟩ := auxiliary_power_energy P₀ Q₀ H hP hPQ hlogP hQ hRes hH hα hαβ hβ
  let b := min 1 (ε/(4*D))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hbcost : D*b^2 ≤ ε/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*D)).mp
      (show b ≤ ε/(4*D) from min_le_right _ _)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hb2 : b^2 ≤ b := by nlinarith only [hb,hb1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb2 hD.le]
  obtain ⟨U,hU,hcofactor⟩ := cofactor_away hA hH hα hαβ hβ hb
  refine ⟨U,hU,?_⟩
  filter_upwards [henergy (ε/4) (by positivity),hcofactor,hdensity,
    eventually_gt_atTop (0:ℕ)] with N henergy hcofactor hdensity hN
  dsimp only at henergy ⊢
  intro x hx f hf hfb hlocal S hSm hSN hSres hSU
  have he := henergy f (fun _ _ _ _ hcop => hf.2 hcop) hfb
    S N b hSm (by exact_mod_cast hN) le_rfl hSN hSres (by
      intro k hk t ht
      exact hcofactor x hx f hf hfb hlocal k hk t (hSU t ht)
        (abs_le.mpr ⟨(hSN ht).1.le,(hSN ht).2⟩))
  have hdensity' : 48*Real.exp 1*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)))).card:ℝ)/N ≤
        ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ 48*Real.exp 1)
    convert hh using 1 <;> field_simp
    norm_num
  linarith only [he,hwidth,hbcost,hdensity']

theorem phase_away_spectral :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ A : ℝ, 0 < A →
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ x^(1/4:ℝ) → f (p^k) = 1) →
      ∀ S : Set ℝ, MeasurableSet S → ∀ T : ℝ, 0 < T → T ≤ N →
      S ⊆ Set.Ioc (-T) T → (∀ t ∈ S, U ≤ |t|) →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
        4/L+canonicalAffineBase C L+canonicalAffineSlope C L*T/N := by
  obtain ⟨C,hC,hcanonical⟩ := canonical_affine_energy
  refine ⟨C,hC,?_⟩
  filter_upwards [hcanonical,eventually_mellin_application_scales,
    eventually_gt_atTop (0:ℝ)] with L hcan hscale hL
  obtain ⟨hP,hPQ,hlogP,hQ,_,hRes⟩ := hscale
  intro A hA
  obtain ⟨U,hU,hex⟩ := exceptional_energy (mellinFirstPrime L) (mellinLastPrime L)
    hP hPQ (by linarith) hQ hRes hA (by positivity : 0<(1:ℝ)/L)
  refine ⟨U,hU,?_⟩
  filter_upwards [hcan hQ,hex] with N hcan hex
  dsimp only at hcan hex
  intro x hx f hf hfb hlocal S hSm T hT hTN hS hSU
  let B := canonicalMellinBands (mellinFirstPrime L) (mellinLastPrime L) (1/12)
  let J := mellinBandCount (mellinLastPrime L) (Real.sqrt (Real.log (N:ℝ))) hQ
  let R := S ∩ mrtNoSmallBand B.bins (B.polynomial f) B.threshold J
  have hRm : MeasurableSet R := hSm.inter
    (mrt_no_small_band_measurable _ _ _ (B.polynomial_continuous f) J)
  have hRN : R ⊆ Set.Ioc (-(N:ℝ)) N := by
    intro t ht
    have h := hS ht.1
    exact ⟨by linarith [h.1],h.2.trans hTN⟩
  have he := hex x hx f hf hfb hlocal R hRm hRN Set.inter_subset_right
    (fun t ht => hSU t ht.1)
  have hc := hcan f (fun _ _ _ _ hcop => hf.2 hcop) hfb S T hSm hT hS
  dsimp only [R,B,J] at he
  linear_combination hc + 4*he

def band (X : ℕ) : Finset ℕ :=
  OAI.JointDickman.largePrimeSet X ((X:ℝ)^(1/4:ℝ))

theorem mem_band {X p : ℕ} :
    p ∈ band X ↔ p ≤ X ∧ p.Prime ∧ (X:ℝ)^(1/4:ℝ) < (p:ℝ) := by
  simp only [band,largePrimeSet,Nat.floor_natCast, mem_filter,Nat.mem_primesLE,and_assoc]

private theorem prefix_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Icc 1 M, (additiveOn P a n - primeMeanOn P a)) =
      ∑ p ∈ P, a p * (((M/p : ℕ):ℝ)-(M:ℝ)/p) := by
  have hsum : (∑ n ∈ Icc 1 M, additiveOn P a n) =
      ∑ p ∈ P, a p * ((M/p : ℕ):ℝ) := by
    calc
      _ = ∑ n ∈ Icc 1 M, ∑ p ∈ P, a p * (if p ∣ n then 1 else 0) := by
        apply sum_congr rfl
        intro n hn
        rw [additiveOn_eq_sum_dvd hP a ((mem_Icc.mp hn).1), sum_filter]
        exact sum_congr rfl (fun p _ => by split_ifs <;> simp)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [← mul_sum, mrt_count_multiples (hP p hp).pos]
  rw [sum_sub_distrib,hsum,sum_const,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,primeMeanOn,mul_sum, mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem prefix_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ p ∈ P, |a p| ≤ K) (M : ℕ) :
    |∑ n ∈ Icc 1 M, (additiveOn P a n - primeMeanOn P a)| ≤ K*(P.card:ℝ) := by
  rw [prefix_sum P hP a M]
  calc
    _ ≤ ∑ p ∈ P, |a p * (((M/p : ℕ):ℝ)-(M:ℝ)/p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, K := by
      apply sum_le_sum
      intro p hp
      have hlo := Nat.floor_le (show (0:ℝ) ≤ (M:ℝ)/p by positivity)
      have hhi := Nat.lt_floor_add_one ((M:ℝ)/p)
      rw [Nat.floor_div_eq_div] at hlo hhi
      have he : |((M/p : ℕ):ℝ)-(M:ℝ)/p| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul]
      simpa using mul_le_mul (ha p hp) he (abs_nonneg _) hK
    _ = _ := by simp [mul_comm]

private theorem additive_abs_of_card (P : Finset ℕ) (a : ℕ → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ p ∈ P, |a p| ≤ K) {n J : ℕ}
    (hJ : (n.primeFactors.filter (· ∈ P)).card ≤ J) :
    |additiveOn P a n| ≤ K*(J:ℝ) := by
  unfold additiveOn
  calc
    _ ≤ ∑ p ∈ n.primeFactors.filter (· ∈ P), |a p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ n.primeFactors.filter (· ∈ P), K :=
      sum_le_sum (fun p hp => ha p (mem_filter.mp hp).2)
    _ ≤ _ := by
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using
        mul_le_mul_of_nonneg_left (by exact_mod_cast hJ : (↑(n.primeFactors.filter (· ∈ P)).card:ℝ)≤J) hK

private theorem mean_abs (P : Finset ℕ) (a : ℕ → ℝ)
    {K : ℝ} (ha : ∀ p ∈ P, |a p| ≤ K) :
    |primeMeanOn P a| ≤ K * ∑ p ∈ P, (1:(ℝ))/(p:ℝ) := by
  unfold primeMeanOn
  calc
    _ ≤ ∑ p ∈ P, |a p/(p:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, K*(1/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p), mul_one_div]
      exact div_le_div_of_nonneg_right (ha p hp) (Nat.cast_nonneg p)
    _ = _ := (mul_sum _ _ _).symm

theorem bounded_large_values {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      |primeMeanOn (band X) a| ≤ K*(-Real.log (1/4)+1) ∧
        ∀ n : ℕ, 0 < n → n ≤ 8*X → |additiveOn (band X) a n| ≤ 5*K := by
  have hm := (rough_prime_mass_bounded (show (0:ℝ) < 1/4 by norm_num)
    (show (1/4:ℝ) ≤ 1 by norm_num)).filter_mono tendsto_natCast_atTop_atTop
  have ht := (eventually_scaled_power_lt (show (1/5:ℝ) < 1/4 by norm_num)
    (show (0:ℝ) < 8 by norm_num) (show (0:ℝ) < 1 by norm_num)).filter_mono
      tendsto_natCast_atTop_atTop
  filter_upwards [hm,ht,eventually_ge_atTop (1:ℕ)] with X hm ht hX
  intro a ha
  refine ⟨(mean_abs _ _ ha).trans
    (mul_le_mul_of_nonneg_left (hm (band X) ?_) hK),?_⟩
  · intro p hp
    obtain ⟨hpx,hp,hy⟩ := mem_band.mp hp
    exact ⟨hp,hy,by exact_mod_cast hpx⟩
  · intro n hn hnX
    let D := n.primeFactors.filter (· ∈ band X)
    have hXr : (1:ℝ) < 8*(X:ℝ) := by
      have hh : (1:ℝ) ≤ X := by exact_mod_cast hX
      linarith
    have hd (p : ℕ) (hp : p ∈ D) : (8*(X:ℝ))^(1/5:ℝ) ≤ (p:ℝ) := by
      have hpp := (mem_band.mp (mem_filter.mp hp).2).2.2
      exact (show (8*(X:ℝ))^(1/5:ℝ) < (X:ℝ)^(1/4:ℝ) by simpa using ht).le.trans hpp.le
    have hprod : (∏ p ∈ D, (p:ℝ)) ≤ 8*(X:ℝ) := by
      have hdvd : (∏ p ∈ D,p) ∣ n :=
        (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      rw [← Nat.cast_prod, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul]
      exact_mod_cast (Nat.le_of_dvd hn hdvd).trans hnX
    have hJ := power_lower_subset_card hXr (show (0:ℝ)<1/5 by norm_num) D hd hprod
    have hJ' : D.card ≤ 5 := hJ.trans (by norm_num)
    simpa only [Nat.cast_ofNat,mul_comm] using additive_abs_of_card _ _ hK ha hJ'

def centeredCoefficient (X : ℕ) (D : ℝ) (a : ℕ → ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if 0 < n ∧ n ≤ 8*X then
      (↑((additiveOn (band X) a n - primeMeanOn (band X) a)/D) : ℂ) else 0,
    by simp⟩

private theorem centeredCoefficient_norm {X : ℕ} {D : ℝ} {a : ℕ → ℝ}
    (hD : 0 < D)
    (hbounded : ∀ n : ℕ, 0 < n → n ≤ 8*X →
      |additiveOn (band X) a n| + |primeMeanOn (band X) a| ≤ D) :
    ∀ n, ‖centeredCoefficient X D a n‖ ≤ 1 := by
  intro n
  change ‖(if 0 < n ∧ n ≤ 8*X then
    (↑((additiveOn (band X) a n - primeMeanOn (band X) a)/D) : ℂ) else 0)‖ ≤ 1
  split_ifs with hn
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hD]
    exact (div_le_one hD).mpr ((abs_sub _ _).trans (hbounded n hn.1 hn.2))
  · simp

private theorem phase_taylor {x D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : |x| ≤ D) :
    ‖Complex.exp ((↑(s/D*x):ℂ)*Complex.I) - 1 - (↑(s/D*x):ℂ)*Complex.I‖ ≤ s^2 := by
  have hw : ‖(↑(s/D*x):ℂ)*Complex.I‖ ≤ s := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (div_nonneg hs hD.le)]
    calc
      _ ≤ (s/D)*D := mul_le_mul_of_nonneg_left hx (div_nonneg hs hD.le)
      _ = s := div_mul_cancel₀ _ hD.ne'
  exact (Complex.norm_exp_sub_one_sub_id_le (hw.trans hs1)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)

private theorem angular_congr {S : Finset ℕ} {f g : ℕ → ℂ}
    (h : ∀ n ∈ S, f n = g n) (t : ℝ) :
    angularMellinPolynomial S f t = angularMellinPolynomial S g t := by
  unfold angularMellinPolynomial
  exact sum_congr rfl (fun n hn => by rw [h n hn])

private theorem set_energy_le_interval (f : ℕ → ℂ) (N : ℕ) {T : ℝ}
    (hT : 0 ≤ T) {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
      ∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2 :=
  mrt_restricted_square_le_interval (angularMellinPolynomial_continuous _ _) hT hS

private theorem high_transfer {X N : ℕ} {D s A B T : ℝ} {a : ℕ → ℝ}
    (hN : 0 < N) (hNX : N ≤ 4*X) (hD : 0 < D) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbounded : ∀ n : ℕ, 0 < n → n ≤ 8*X →
      |additiveOn (band X) a n| + |primeMeanOn (band X) a| ≤ D)
    {S : Set ℝ} (hT : 0 < T) (hS : S ⊆ Set.Ioc (-T) T)
    (hphase : (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (phase (band X) a (s/D)) t‖^2) ≤ A+B*T/N)
    (hone : (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (phase ∅ a (s/D)) t‖^2) ≤ A+B*T/N) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredCoefficient X D a) t‖^2) ≤
      8/s^2*(A+B*T/N)+128*Real.exp 1*s^2*(T/N+1) := by
  let P := band X
  let g := centeredCoefficient X D a
  let F := phase P a (s/D)
  let G := phase ∅ a (s/D)
  let c := Complex.exp ((↑(s/D*primeMeanOn P a):ℂ)*Complex.I)
  let ω := (s:ℂ)*Complex.I
  let K := Ioc N (2*N)
  let r : ℕ → ℂ := fun n => if n ∈ K then F n-c*G n-ω*g n else 0
  have hc : ‖c‖ ≤ 1 := by simp [c,Complex.norm_exp,Complex.mul_re]
  have hw : ‖ω‖ = s := by simp [ω,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hr (n : ℕ) : ‖r n‖ ≤ 2*s^2 := by
    by_cases hn : n ∈ K
    · have hnp : 0 < n := hN.trans (mem_Ioc.mp hn).1
      have hnx : n ≤ 8*X := by have hh := (mem_Ioc.mp hn).2; omega
      have hz := hbounded n hnp hnx
      have hzn : |additiveOn P a n| ≤ D := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hz
      have hm : |primeMeanOn P a| ≤ D := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hz
      have hF : F n = Complex.exp ((↑(s/D*additiveOn P a n):ℂ)*Complex.I) := by
        simp [F,phase,hnp.ne']
      have hG : G n = 1 := by simp [G,phase,hnp.ne',additiveOn]
      have hg : g n = (↑((additiveOn P a n-primeMeanOn P a)/D):ℂ) := by
        simp [g,P,centeredCoefficient,hnp,hnx]
      have heq : r n =
          (F n-1-(↑(s/D*additiveOn P a n):ℂ)*Complex.I) -
          (c-1-(↑(s/D*primeMeanOn P a):ℂ)*Complex.I) := by
        simp only [r,hn,ite_true,hG,mul_one,hg,ω]
        push_cast
        ring
      rw [heq,hF]
      exact (norm_sub_le _ _).trans (by
        change _ + ‖Complex.exp ((↑(s/D*primeMeanOn P a):ℂ)*Complex.I) -
          1 - (↑(s/D*primeMeanOn P a):ℂ)*Complex.I‖ ≤ _
        linarith [phase_taylor hD hs.le hs1 hzn,phase_taylor hD hs.le hs1 hm])
    · simp [r,hn,sq_nonneg]
  have hid (t : ℝ) :
      angularMellinPolynomial K (fun n => (F n-c*G n)-(1:ℂ)*r n) t =
        ω*angularMellinPolynomial K g t := by
    rw [← angularMellinPolynomial_const_mul]
    apply angular_congr
    intro n hn
    simp only [r,hn,ite_true,one_mul,sub_sub_cancel]
  have he₁ := angularMellin_centered_energy K F G hc hT.le hS
  have he₂ := angularMellin_centered_energy K (fun n => F n-c*G n) r
    (norm_one.le : ‖(1:ℂ)‖ ≤ 1) hT.le hS
  simp_rw [hid,norm_mul,hw,mul_pow,MeasureTheory.integral_const_mul] at he₂
  have he₃ := (set_energy_le_interval r N hT.le hS).trans
    (angularMellin_dyadic_mean_square r (by positivity) hr hN hT)
  change (∫ t in S, ‖angularMellinPolynomial K g t‖^2) ≤ _
  have hcost : s^2*(∫ t in S, ‖angularMellinPolynomial K g t‖^2) ≤
      8*(A+B*T/N)+128*Real.exp 1*s^4*(T/N+1) := by
    linear_combination he₂ + 2*he₁ + 4*hphase + 4*hone + 2*he₃
  calc
    _ ≤ (8*(A+B*T/N)+128*Real.exp 1*s^4*(T/N+1))/s^2 :=
      (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by simpa [mul_comm] using hcost)
    _ = _ := by field_simp

private theorem small_frequency_energy {K D c U δ : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hc : 0 < c) (hU : 0 < U) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      ∀ N : ℕ, c*(X:ℝ) ≤ N → N ≤ 4*X →
      (∫ t in -U..U, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredCoefficient X D a) t‖^2) ≤ δ := by
  obtain ⟨C,hC,hcheb⟩ := PrimeSums.chebyshev
  let e := Real.sqrt (δ/(2*U))
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hlim : Tendsto (fun X : ℕ => (5+3*U)*K*C/(D*c*Real.log X)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos hD hc)
  filter_upwards [hlim.eventually (eventually_le_nhds he),eventually_ge_atTop (2:ℕ)]
    with X herr hX
  intro a ha N hNX hNX'
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hn : (0:ℝ) < N := (mul_pos hc hx).trans_le hNX
  have hX2 : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < Real.log (X:ℝ) := Real.log_pos (by linarith)
  let f := centeredCoefficient X D a
  let P := band X
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_band.mp hp).2.1
  have hcP : (P.card:ℝ) ≤ C*(X:ℝ)/Real.log X := by
    have hh : P.card ≤ Nat.primeCounting X := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card (fun p hp =>
        Nat.mem_primesLE.mpr ⟨(mem_band.mp hp).1,hP p hp⟩)
    exact (show (P.card:ℝ) ≤ Nat.primeCounting X by exact_mod_cast hh).trans
      (by simpa only [Nat.floor_natCast] using hcheb (X:ℝ) hX2)
  have hprefix (u : ℝ) (hu : u ∈ Set.Icc (N:ℝ) (2*(N:ℝ))) :
      ‖∑ n ∈ Icc 0 ⌊u⌋₊, f n‖ ≤ K*(P.card:ℝ)/D := by
    have hu0 : 0 ≤ u := hn.le.trans hu.1
    have huX : ⌊u⌋₊ ≤ 8*X := by
      have hh : (N:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hNX'
      exact_mod_cast (Nat.floor_le hu0).trans (hu.2.trans (by linarith : 2*(N:ℝ) ≤ 8*(X:ℝ)))
    rw [← insert_left_Ioc (Nat.zero_le ⌊u⌋₊),sum_insert (by simp),f.map_zero,zero_add]
    have hi : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by
      ext n
      simp only [mem_Ioc,mem_Icc]
      omega
    rw [hi]
    have hd (n : ℕ) (hn' : n ∈ Icc 1 ⌊u⌋₊) :
        f n = (↑((additiveOn P a n-primeMeanOn P a)/D):ℂ) := by
      obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn'
      simp [f,P,centeredCoefficient,show 0<n by omega,hn₂.trans huX]
    rw [sum_congr rfl hd,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      ← sum_div,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (prefix_error P hP a hK ha _) hD.le
  have hamp (t : ℝ) (ht : |t| ≤ U) :
      ‖angularMellinPolynomial (Ioc N (2*N)) f t‖ ≤ e := by
    have hh := angularMellinPolynomial_le_of_prefix_interval f hn
      (by linarith : (N:ℝ) ≤ 2*N) (by linarith : 2*(N:ℝ) ≤ 4*N)
      hU.le (by positivity : 0 ≤ K*(P.card:ℝ)/D) ht hprefix
    have hcast : 2*(N:ℝ) = ((2*N:ℕ):ℝ) := by simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [hcast,Nat.floor_natCast,Nat.floor_natCast] at hh
    apply hh.trans
    calc
      _ ≤ (5+3*U)*(K*(C*(X:ℝ)/Real.log X)/D)/(c*(X:ℝ)) := by
        calc
          _ ≤ (5+3*U)*(K*(C*(X:ℝ)/Real.log X)/D)/N := by
            gcongr
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hc hx) hNX
      _ = (5+3*U)*K*C/(D*c*Real.log X) := by field_simp [hx.ne']
      _ ≤ _ := herr
  have hh := angularMellin_bounded_energy_le _ f hU.le he.le hamp
  apply hh.trans_eq
  dsimp [e]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

def valueBound (K : ℝ) : ℝ :=
  5*K+K*(-Real.log (1/4)+1)+1

private theorem valueBound_pos {K : ℝ} (hK : 0 ≤ K) : 0 < valueBound K := by
  have hlog : Real.log (1/4:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hm : 0 ≤ K*(-Real.log (1/4)+1) := mul_nonneg hK (by linarith)
  unfold valueBound
  linarith

private theorem valueBound_eventually {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      ∀ n : ℕ, 0 < n → n ≤ 8*X →
        |additiveOn (band X) a n| + |primeMeanOn (band X) a| ≤ valueBound K := by
  filter_upwards [bounded_large_values hK] with X hX a ha n hn hnX
  obtain ⟨hμ,hz⟩ := hX a ha
  unfold valueBound
  linarith [hz n hn hnX]

theorem uniform_affine {K c δ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      ∀ N : ℕ, c*(X:ℝ) ≤ N → N ≤ 4*X → ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredCoefficient X (valueBound K) a) t‖^2) ≤ δ+b*T/N := by
  let s := min 1 (δ/(384*Real.exp 1))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  let q := 8/s^2
  have hq : 0 < q := by positivity
  have hcost : 128*Real.exp 1*s^2 ≤ δ/3 := by
    have hs2 : s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
    have hsmall := (le_div_iff₀ (show 0 < 384*Real.exp 1 by positivity)).mp
      (show s ≤ δ/(384*Real.exp 1) from min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 128*Real.exp 1 by positivity)]
  obtain ⟨C,hC,hhigh⟩ := phase_away_spectral
  have hlim := (canonical_affine_application_budget C 4 1 0).const_mul q
  simp only [mul_zero,one_mul,add_zero] at hlim
  obtain ⟨L,hL,hLpos,hLsmall,hhigh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((canonical_affine_nonneg hC.le).and
    (((hlim.eventually (eventually_le_nhds (show 0 < δ/3 by positivity)))).and hhigh))).exists
  let A := 4/L+canonicalAffineBase C L
  let B := canonicalAffineSlope C L
  have hB : 0 ≤ B := hLpos.2
  have hAq : q*A ≤ δ/3 := by
    have hterm : 0 ≤ q*(B/L) := by positivity
    linarith only [hLsmall,hterm,show q*(A+B/L)=q*A+q*(B/L) by ring]
  obtain ⟨U,hU,hhigh⟩ := hhigh 4 (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hhigh
  let b := q*B+128*Real.exp 1*s^2
  have hb : 0 ≤ b := by positivity
  refine ⟨b+32*Real.exp 1*(1:ℝ)^2,by positivity,?_⟩
  have hxlim : Tendsto (fun X : ℕ => c*(X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [small_frequency_energy hK (valueBound_pos hK) hc hU
      (show 0 < δ/3 by positivity),valueBound_eventually hK,
      hxlim.eventually (eventually_ge_atTop (M:ℝ)),eventually_gt_atTop (0:ℕ)]
    with X hlo hbounded hXM hX
  intro a ha N hNX hNX'
  have hN : 0 < N := by
    have hh : (0:ℝ) < N := (mul_pos hc (by exact_mod_cast hX)).trans_le hNX
    exact_mod_cast hh
  have hNM : M ≤ N := by exact_mod_cast hXM.trans hNX
  have hNXr : (N:ℝ)/4 ≤ X := by
    have hh : (N:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hNX'
    linarith
  let g := centeredCoefficient X (valueBound K) a
  apply angularMellin_extend_affine g (by norm_num : (0:ℝ)≤1)
    (centeredCoefficient_norm (valueBound_pos hK) (hbounded a ha)) hδ.le hb hN
  intro T hT hTN
  let S := Set.Ioc (-T) T \ Set.Ioc (-U) U
  have hSm : MeasurableSet S := measurableSet_Ioc.diff measurableSet_Ioc
  have hST : ∀ t ∈ S, U ≤ |t| := by
    intro t ht
    by_contra h
    have ht' := abs_lt.mp (lt_of_not_ge h)
    exact ht.2 ⟨ht'.1,ht'.2.le⟩
  have hTpos : 0 < T := by linarith
  have hphase (P : Finset ℕ) (hP : ∀ p ∈ P, (X:ℝ)^(1/4:ℝ)<(p:ℝ)) :=
    hM N hNM X hNXr (phase P a (s/valueBound K))
      (phase_multiplicative _ _ _) (phase_norm _ _ _)
      (fun p k hp hpx => phase_prime_pow_of_notMem hp
        (fun hpP => (not_lt_of_ge hpx) (hP p hpP)) a _ k)
      S hSm T hTpos hTN Set.sdiff_subset hST
  have hupper := high_transfer hN hNX' (valueBound_pos hK) hs hs1
    (hbounded a ha) hTpos Set.sdiff_subset
    (hphase (band X) (fun p hp => (mem_band.mp hp).2.2)) (hphase ∅ (by simp))
  have hlo' := hlo a ha N hNX hNX'
  have hsplit := angularMellin_frequency_split (Ioc N (2*N)) g hTpos.le hU.le
  have hexpand : q*(A+B*T/N)+128*Real.exp 1*s^2*(T/N+1) =
      q*A+128*Real.exp 1*s^2+b*T/N := by unfold b; ring
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) g t‖^2) ≤
    q*(A+B*T/N)+128*Real.exp 1*s^2*(T/N+1) at hupper
  rw [hexpand] at hupper
  linear_combination hsplit+hlo'+hupper+hAq+hcost

open OAI.JointDickman.PublishedInputs

private theorem centered_window_eq {X H n : ℕ} {D : ℝ} {a : ℕ → ℝ}
    (hH : 0 < H) (hHX : H ≤ X) (hnX : n ≤ X) :
    complexShortAverage (centeredCoefficient X D a) H n =
      (↑((shortAverage H (additiveOn (band X) a) n - primeMeanOn (band X) a)/D) : ℂ) := by
  have hi : Ioc n (n+H) = Ico (n+1) (n+H+1) := by
    ext m
    simp only [mem_Ioc,mem_Ico]
    omega
  simp only [complexShortAverage,← Nat.cast_add,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [hi,sum_Ico_eq_sum_range,show n+H+1-(n+1)=H by omega]
  have ht (h : ℕ) (hh : h ∈ range H) :
      centeredCoefficient X D a (n+1+h) =
        (↑((additiveOn (band X) a (n+(h+1))-primeMeanOn (band X) a)/D) : ℂ) := by
    have hh' := mem_range.mp hh
    rw [show n+1+h=n+(h+1) by omega]
    simp [centeredCoefficient,show 0<n+(h+1) by omega,
      show n+(h+1)≤8*X by omega]
  rw [sum_congr rfl ht,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div]
  congr 1
  simp only [← sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,shortAverage]
  field_simp [show (H:ℝ) ≠ 0 by exact_mod_cast hH.ne']

private theorem integerWindow_norm (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {H : ℕ} (hH : 0 < H) {z : ℝ} (hz : 0 ≤ z) :
    ‖complexShortAverage f H z‖ ≤ 1 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  rw [complexShortAverage,Nat.floor_add_natCast hz,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hHr]
  apply (div_le_one hHr).mpr
  calc
    _ ≤ ∑ n ∈ Ioc ⌊z⌋₊ (⌊z⌋₊+H), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊z⌋₊ (⌊z⌋₊+H), (1:ℝ) := sum_le_sum (fun n _ => hf n)
    _ = _ := by simp

private theorem dyadic_cover (f : ℝ → ℝ)
    (hi : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hinit : ∀ M : ℝ, 0 ≤ M → (∫ z in (0:ℝ)..M, f z) ≤ M)
    {X e : ℝ} (he : 0 ≤ e) (r : ℕ)
    (hb : ∀ j : ℕ, j < r →
      (∫ z in ((1/2:ℝ)^(j+1)*X)..(2*((1/2:ℝ)^(j+1)*X)), f z) ≤
        e*((1/2:ℝ)^(j+1)*X)) (hX : 0 ≤ X) :
    (∫ z in (0:ℝ)..X, f z) ≤ ((1/2:ℝ)^r+e)*X := by
  let y (j : ℕ) := (1/2:ℝ)^j*X
  have htop : ∀ j : ℕ, j ≤ r → (∫ z in (y j)..X, f z) ≤ e*(X-y j) := by
    intro j
    induction j with
    | zero => simp [y]
    | succ j ih =>
      intro hj
      have hy : 2*y (j+1) = y j := by dsimp [y]; rw [pow_succ]; ring
      have hstep := hb j (by omega : j < r)
      change (∫ z in (y (j+1))..(2*y (j+1)), f z) ≤ e*y (j+1) at hstep
      rw [hy] at hstep
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (y (j+1)) (y j)) (hi (y j) X)]
      nlinarith only [hstep,ih (by omega : j ≤ r),congrArg (fun x : ℝ => e*x) hy]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (y r)) (hi (y r) X)]
  have hy0 : 0 ≤ y r := by dsimp [y]; positivity
  have heq : ((1/2:ℝ)^r+e)*X = y r+e*X := by dsimp [y]; ring
  rw [heq]
  nlinarith only [hinit (y r) hy0,htop r le_rfl,mul_nonneg he hy0]

private theorem window_energy {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (Hmin : ℕ) :
    ∃ H : ℕ, Hmin ≤ H ∧ 0 < H ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
        (1/(X:ℝ))*(∑ n ∈ Icc H X,
          ‖complexShortAverage (centeredCoefficient X (valueBound K) a) H n‖^2) < ε := by
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).eventually
      (eventually_lt_nhds (show 0 < ε/4 by positivity))).exists
  let c := (1/2:ℝ)^r/2
  have hc : 0 < c := by positivity
  obtain ⟨η,hη,hηhalf,m,hm,hparam⟩ :=
    exists_mellin_smoothing_parameters (show 0 < ε/8 by positivity)
  obtain ⟨C,hC,hwindow⟩ := shortAverage_of_dyadic_affine η hη hηhalf m hm
  let d := ε/(64*C)
  have hd : 0 < d := by positivity
  obtain ⟨b,hb,haffine⟩ := uniform_affine hK hc hd
  have hlim : Tendsto (fun H : ℝ =>
      C*(8*d+16*b/H+6/H)+2*(3/(m:ℝ)+13/H+16*η)^2)
      atTop (𝓝 (C*(8*d)+2*(3/(m:ℝ)+16*η)^2)) := by
    have h₁ := tendsto_inv_atTop_zero.const_mul (16*b : ℝ)
    have h₂ := tendsto_inv_atTop_zero.const_mul (6:ℝ)
    have h₃ := tendsto_inv_atTop_zero.const_mul (13:ℝ)
    convert (((h₁.const_add (8*d)).add h₂).const_mul C).add
      ((((h₃.const_add (3/(m:ℝ))).add_const (16*η)).pow 2).const_mul 2) using 1 <;>
      simp [div_eq_mul_inv]
  have hlimsmall : C*(8*d)+2*(3/(m:ℝ)+16*η)^2 < ε/4 := by
    have hdC : C*(8*d) = ε/8 := by unfold d; field_simp; norm_num
    linarith only [hdC,hparam]
  obtain ⟨H,hHmin,hH,hbudget⟩ := ((eventually_ge_atTop Hmin).and
    ((eventually_gt_atTop (0:ℕ)).and
      ((hlim.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_le_nhds hlimsmall)))).exists
  refine ⟨H,hHmin,hH,?_⟩
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hxlim : Tendsto (fun X : ℕ => c*(X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hinv : Tendsto (fun X : ℕ => 1/(X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [haffine,valueBound_eventually hK,
    hxlim.eventually (eventually_ge_atTop (max 2 ((H:ℝ)^2))),
    hinv.eventually (eventually_lt_nhds (show 0 < ε/4 by positivity)),
    eventually_gt_atTop (0:ℕ)] with X haff hbounded hcX hinvX hX
  intro a ha
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  let g := centeredCoefficient X (valueBound K) a
  have hg := centeredCoefficient_norm (valueBound_pos hK) (hbounded a ha)
  let W (z : ℝ) := ‖complexShortAverage g H z‖^2
  have hW (z : ℝ) (hz : 0 ≤ z) : W z ≤ 1 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (integerWindow_norm g hg hH hz) 2).trans_eq (by norm_num)
  have hi := complexShortAverage_sq_integrable_any g hHr
  have hinit (M : ℝ) (hM : 0 ≤ M) : (∫ z in (0:ℝ)..M, W z) ≤ M := by
    have hh := intervalIntegral.integral_mono_on hM (hi 0 M)
      (intervalIntegrable_const (c := (1:ℝ))) (fun z hz => hW z hz.1)
    simpa using hh
  have hdyad (j : ℕ) (hj : j < r) :
      let Y := (1/2:ℝ)^(j+1)*(X:ℝ)
      (∫ z in Y..2*Y, W z) ≤ (ε/4)*Y := by
    dsimp only
    let Y := (1/2:ℝ)^(j+1)*(X:ℝ)
    change (∫ z in Y..2*Y, W z) ≤ (ε/4)*Y
    have hry : (1/2:ℝ)^r ≤ (1/2:ℝ)^(j+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hYlo : 2*(c*(X:ℝ)) ≤ Y := by
      have hh := mul_le_mul_of_nonneg_right hry hXr.le
      unfold Y c
      linarith
    have hYhi : Y ≤ X := by
      exact mul_le_of_le_one_left hXr.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hY2 : 2 ≤ Y := by linarith [le_max_left (2:ℝ) ((H:ℝ)^2)]
    have hYH : (H:ℝ)^2 ≤ Y := by
      linarith [le_max_right (2:ℝ) ((H:ℝ)^2),sq_nonneg (H:ℝ)]
    have hYpos : 0 < Y := by linarith
    have hflo : c*(X:ℝ) ≤ (⌊Y⌋₊:ℝ) := by
      have h := Nat.lt_floor_add_one Y
      linarith [le_max_left (2:ℝ) ((H:ℝ)^2)]
    have hfhi : (⌊Y⌋₊:ℝ) ≤ X := (Nat.floor_le hYpos.le).trans hYhi
    have hcX0 : 0 ≤ c*(X:ℝ) := by positivity
    have hspec (N : ℕ) (hN : N=⌊Y⌋₊ ∨ N=2*⌊Y⌋₊) (T : ℝ) (hT : 1 ≤ T) :
        (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) g t‖^2) ≤ d+b*T/N := by
      apply haff a ha N _ _ T hT
      · rcases hN with rfl | rfl
        · exact hflo
        · push_cast
          linarith
      · have hh : (N:ℝ) ≤ 4*(X:ℝ) := by
          rcases hN with rfl | rfl <;> push_cast <;> linarith
        exact_mod_cast hh
    have hh := (hwindow g hg Y H d b hY2 hH1 hYH hd.le hb hspec).trans hbudget
    apply (div_le_iff₀ hYpos).mp
    simpa only [div_eq_mul_inv,one_mul,mul_comm (Y⁻¹)] using hh
  have hcover := dyadic_cover W hi hinit (show 0 ≤ ε/4 by positivity) r hdyad hXr.le
  have hsum : (∑ n ∈ Icc H X, W n) ≤ ((1/2:ℝ)^r+ε/4)*(X:ℝ)+1 := by
    have hsub : Icc H X ⊆ insert X (Ico 0 X) := by
      intro n hn
      have hh := (mem_Icc.mp hn).2
      simp only [mem_insert,mem_Ico]
      omega
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    rw [sum_insert (by simp)]
    change W X + (∑ n ∈ Ico 0 X, ‖complexShortAverage g H n‖^2) ≤ _
    rw [complexShortAverage_discrete_energy g hH 0 X (Nat.zero_le X)]
    norm_num only [Nat.cast_zero]
    linarith only [hcover,hW X (Nat.cast_nonneg X)]
  calc
    _ ≤ (1/(X:ℝ))*(((1/2:ℝ)^r+ε/4)*(X:ℝ)+1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1/2:ℝ)^r+ε/4+1/(X:ℝ) := by field_simp
    _ < ε := by linarith only [hr,hinvX,hε]

theorem large_eventual {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (Hmin : ℕ) :
    ∃ H : ℕ, Hmin ≤ H ∧ 0 < H ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      (1/(X:ℝ))*(∑ n ∈ Icc H X,
        (shortAverage H (additiveOn (band X) a) n-primeMeanOn (band X) a)^2) < ε := by
  let D := valueBound K
  have hD : 0 < D := valueBound_pos hK
  obtain ⟨H,hHmin,hH,henergy⟩ := window_energy hK (show 0 < ε/D^2 by positivity) Hmin
  refine ⟨H,hHmin,hH,?_⟩
  filter_upwards [henergy,eventually_ge_atTop H] with X henergy hHX
  intro a ha
  have h := henergy a ha
  have heq (n : ℕ) (hn : n ∈ Icc H X) :
      ‖complexShortAverage (centeredCoefficient X D a) H n‖^2 =
        (shortAverage H (additiveOn (band X) a) n-primeMeanOn (band X) a)^2/D^2 := by
    rw [centered_window_eq hH hHX (mem_Icc.mp hn).2,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,div_pow]
  change (1/(X:ℝ))*(∑ n ∈ Icc H X,
    ‖complexShortAverage (centeredCoefficient X D a) H n‖^2) < ε/D^2 at h
  rw [sum_congr rfl heq,← sum_div,← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hD)).mp h

end LargePrimes

theorem weak_mangerel_short_interval {K V ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (Hmin : ℕ) :
    ∃ H : ℕ, Hmin ≤ H ∧ 0 < H ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ Nat.primesLE X, |a p| ≤ K) →
      primeVariance X a ≤ V →
      (1/(X:ℝ))*(∑ n ∈ Icc H X,
        (shortAverage H (truncatedAdditive X a) n-primeMean X a)^2) < ε := by
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨H₀,hH₀⟩ := exists_nat_gt (8*V/(ε/4))
  obtain ⟨H,hmin,hH,hlarge⟩ := LargePrimes.large_eventual hK hε' (max Hmin H₀)
  have hsize : 8*V ≤ (ε/4)*(H:ℝ) := by
    have hle : (H₀:ℝ) ≤ H := by exact_mod_cast (le_max_right Hmin H₀).trans hmin
    rw [mul_comm (ε/4) (H:ℝ)]
    exact ((div_lt_iff₀ hε').mp hH₀).le.trans (mul_le_mul_of_nonneg_right hle hε'.le)
  refine ⟨H,(le_max_left Hmin H₀).trans hmin,hH,?_⟩
  filter_upwards [SmallPrimes.small_eventual hK hε' hH hsize,hlarge] with X hsmall hlarge
  intro a ha hv
  let P := Nat.primesLE X
  let s (p : ℕ) := (p:ℝ) ≤ (X:ℝ)^(1/4:ℝ)
  have hband : LargePrimes.band X = P.filter (fun p => ¬s p) := by
    ext p
    simp only [LargePrimes.mem_band,P,s,mem_filter,Nat.mem_primesLE,not_le,and_assoc]
  have hmean : primeMeanOn (SmallPrimes.band X) a + primeMeanOn (LargePrimes.band X) a =
      primeMean X a := by
    rw [hband]
    exact sum_filter_add_sum_filter_not P s _
  have hadd (n : ℕ) :
      additiveOn (SmallPrimes.band X) a n + additiveOn (LargePrimes.band X) a n =
        truncatedAdditive X a n := by
    rw [hband]
    exact additiveOn_partition P s a n
  let u n := shortAverage H (additiveOn (SmallPrimes.band X) a) n -
    primeMeanOn (SmallPrimes.band X) a
  let v n := shortAverage H (additiveOn (LargePrimes.band X) a) n -
    primeMeanOn (LargePrimes.band X) a
  have hpoint (n : ℕ) :
      (shortAverage H (truncatedAdditive X a) n-primeMean X a)^2 ≤ 2*(u n)^2+2*(v n)^2 := by
    have havg := (shortAverage_add H (additiveOn (SmallPrimes.band X) a)
      (additiveOn (LargePrimes.band X) a) n).symm
    simp only [hadd] at havg
    have heq : shortAverage H (truncatedAdditive X a) n-primeMean X a = u n+v n := by
      dsimp only [u,v]
      linarith only [havg,hmean]
    rw [heq]
    nlinarith only [sq_nonneg (u n-v n)]
  have hu : (1/(X:ℝ))*(∑ n ∈ Icc H X, (u n)^2) < ε/4 := hsmall a ha hv
  have hv' : (1/(X:ℝ))*(∑ n ∈ Icc H X, (v n)^2) < ε/4 :=
    hlarge a (fun p hp => ha p (mem_filter.mp (hband ▸ hp)).1)
  calc
    _ ≤ (1/(X:ℝ))*(∑ n ∈ Icc H X, (2*(u n)^2+2*(v n)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hpoint n) (by positivity)
    _ < ε := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hu,hv']

end

namespace Moments

open OAI.JointDickman OAI.TwoPointCorrelations

private def indicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private noncomputable def centered (p n : ℕ) : ℝ := indicator p n - 1 / (p : ℝ)

private theorem centered_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    additiveOn P a n - primeMeanOn P a = ∑ p ∈ P, a p * centered p n := by
  rw [additiveOn_eq_sum_dvd hP a hn, sum_filter, primeMeanOn, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  unfold centered indicator
  split_ifs <;> ring

private theorem floor_error (X p : ℕ) :
    |((X / p : ℕ) : ℝ) - (X : ℝ) / p| ≤ 1 := by
  have hlo := Nat.floor_le (show (0 : ℝ) ≤ (X : ℝ) / p by positivity)
  have hhi := Nat.lt_floor_add_one ((X : ℝ) / p)
  rw [Nat.floor_div_eq_div] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

private theorem count_le (X p : ℕ) : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := by
  have h := Nat.floor_le (show 0 ≤ (X : ℝ) / p by positivity)
  rwa [Nat.floor_div_eq_div] at h

private theorem indicator_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    indicator p n * indicator q n = indicator (if p = q then p else p*q) n := by
  by_cases he : p = q
  · subst q
    by_cases hd : p ∣ n <;> simp [indicator, hd]
  · have hcop := (Nat.coprime_primes hp hq).mpr he
    rw [ite_eq_right he]
    have hd : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [indicator, hd, hp', hq']

private theorem centered_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (X : ℕ) :
    (∑ n ∈ Icc 1 X, centered p n * centered q n) =
      ((X / (if p = q then p else p*q) : ℕ) : ℝ) -
      (1 / (q : ℝ)) * ((X / p : ℕ) : ℝ) -
      (1 / (p : ℝ)) * ((X / q : ℕ) : ℝ) + (X : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) := by
  have hc (r : ℕ) (hr : 0 < r) :
      ∑ n ∈ Icc 1 X, indicator r n = ((X / r : ℕ) : ℝ) :=
    mrt_count_multiples hr X
  have hr : 0 < (if p = q then p else p*q) := by split_ifs; exact hp.pos; exact Nat.mul_pos hp.pos hq.pos
  have he (n : ℕ) :
      centered p n * centered q n = indicator (if p = q then p else p*q) n -
        (1 / (q : ℝ)) * indicator p n - (1 / (p : ℝ)) * indicator q n +
        (1 / (p : ℝ) * (1 / (q : ℝ))) := by
    rw [← indicator_pair hp hq]
    unfold centered
    ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc _ hr, hc p hp.pos,
    hc q hq.pos]
  simp [Nat.card_Icc]; ring

private theorem second_expand {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, (additiveOn P a n - primeMeanOn P a)^2) =
      ∑ p ∈ P, ∑ q ∈ P, a p * a q * ∑ n ∈ Icc 1 X, centered p n * centered q n := by
  calc
    _ = ∑ n ∈ Icc 1 X, (∑ p ∈ P, a p * centered p n)^2 :=
      sum_congr rfl (fun n hn => by rw [centered_sum hP a (mem_Icc.mp hn).1])
    _ = _ := by
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm (s := Icc 1 X)]
      apply sum_congr rfl
      intro p hp
      rw [sum_comm (s := Icc 1 X)]
      apply sum_congr rfl
      intro q hq
      rw [mul_sum]
      exact sum_congr rfl (fun n hn => by ring)

private theorem weighted_cauchy (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (a b : ℕ → ℝ) :
    (∑ p ∈ P, a p * b p)^2 ≤ primeVarianceOn P a * ∑ p ∈ P, (p : ℝ) * (b p)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul P (fun _ _ => by positivity)
    (fun _ _ => by positivity)
  intro p hp
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne'
  field_simp
  exact le_rfl

private theorem small_second {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) {X : ℕ} (hsmall : ∀ p ∈ P, (p : ℝ) ≤ Real.sqrt X) :
    (∑ n ∈ Icc 1 X, (additiveOn P a n - primeMeanOn P a)^2) ≤
      4 * (X : ℝ) * primeVarianceOn P a := by
  have hdiag (p : ℕ) (hp : p ∈ P) :
      (∑ n ∈ Icc 1 X, centered p n * centered p n) ≤ (X : ℝ) / p + 3 := by
    rw [centered_pair (hP p hp) (hP p hp), ite_eq_left rfl]
    have hw : 1 / (p : ℝ) ≤ 1 := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
      exact div_le_one_of_le₀ hp1 (by positivity)
    have he := (abs_le.mp (floor_error X p)).1
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 / (p : ℝ) by positivity)
    have hXw : (X : ℝ) / p = (X : ℝ) * (1 / (p : ℝ)) := by ring
    rw [hXw] at h ⊢
    have hc := count_le X p
    rw [hXw] at hc
    nlinarith only [h, hw, hc, show 0 ≤ (X : ℝ)*(1/(p:ℝ))^2 by positivity]
  have hoff (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
      |∑ n ∈ Icc 1 X, centered p n * centered q n| ≤ 3 := by
    rw [centered_pair (hP p hp) (hP q hq), ite_eq_right hne]
    have he :
        (((X / (p*q) : ℕ) : ℝ) - (1 / (q : ℝ)) * ((X / p : ℕ) : ℝ) -
          (1 / (p : ℝ)) * ((X / q : ℕ) : ℝ) + (X : ℝ)*(1/(p:ℝ)*(1/(q:ℝ)))) =
        (((X / (p*q) : ℕ) : ℝ) - (X : ℝ)/(p*q : ℕ)) -
          (1 / (q : ℝ)) * (((X/p : ℕ) : ℝ) - (X : ℝ)/p) -
          (1 / (p : ℝ)) * (((X/q : ℕ) : ℝ) - (X : ℝ)/q) := by
      push_cast
      ring
    rw [he]
    have hw (r : ℕ) (hr : r ∈ P) : 1 / (r : ℝ) ≤ 1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast (hP r hr).one_lt.le
    calc
      _ ≤ |((X / (p*q) : ℕ) : ℝ) - (X : ℝ)/(p*q : ℕ)| +
          |(1 / (q : ℝ)) * (((X/p : ℕ) : ℝ) - (X : ℝ)/p)| +
          |(1 / (p : ℝ)) * (((X/q : ℕ) : ℝ) - (X : ℝ)/q)| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ 1 + 1 + 1 := by
        simp_rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 / (p : ℝ) by positivity),
          abs_of_nonneg (show 0 ≤ 1 / (q : ℝ) by positivity)]
        exact add_le_add (add_le_add (floor_error X (p*q))
          (by simpa using mul_le_mul (hw q hq) (floor_error X p) (abs_nonneg _) (by norm_num)))
          (by simpa using mul_le_mul (hw p hp) (floor_error X q) (abs_nonneg _) (by norm_num))
      _ = _ := by norm_num
  have hc : (P.card : ℝ) ≤ Real.sqrt X := by
    have hcard : P.card ≤ ⌊Real.sqrt X⌋₊ := by
      calc
        _ ≤ (Icc 1 ⌊Real.sqrt X⌋₊).card :=
          card_le_card fun p hp => mem_Icc.mpr ⟨(hP p hp).pos, Nat.le_floor (hsmall p hp)⟩
        _ = _ := by simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hpsum : (∑ p ∈ P, (p : ℝ)) ≤ X := by
    calc
      _ ≤ ∑ _p ∈ P, Real.sqrt X := sum_le_sum hsmall
      _ = (P.card : ℝ) * Real.sqrt X := by simp
      _ ≤ (Real.sqrt X)^2 := by rw [pow_two]; gcongr
      _ = _ := Real.sq_sqrt (Nat.cast_nonneg X)
  have ha : (∑ p ∈ P, |a p|)^2 ≤ primeVarianceOn P a * X := by
    have h := weighted_cauchy P (fun p hp => (hP p hp).pos) (fun p => |a p|) 1
    simp only [Pi.one_apply, mul_one, one_pow, primeVarianceOn, sq_abs] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_left hpsum (primeVarianceOn_nonneg P a))
  rw [second_expand hP a X]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((if p = q then (X : ℝ) * (a p)^2 / p else 0) + 3 * (|a p| * |a q|)) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases he : p = q
      · subst q
        rw [ite_eq_left rfl, ← pow_two (|a p|), sq_abs, ← pow_two (a p)]
        have h := mul_le_mul_of_nonneg_left (hdiag p hp) (sq_nonneg (a p))
        convert h using 1
        ring
      · rw [ite_eq_right he, zero_add]
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul, mul_comm (3 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hoff p q hp hq he) (by positivity)
    _ = (X : ℝ)*primeVarianceOn P a + 3 * (∑ p ∈ P, |a p|)^2 := by
      simp_rw [sum_add_distrib]
      have hd : (∑ p ∈ P, ∑ q ∈ P, if p = q then (X : ℝ) * (a p)^2 / p else 0) =
          (X : ℝ)*primeVarianceOn P a := by
        rw [primeVarianceOn, mul_sum]
        apply sum_congr rfl
        intro p hp
        simp [hp, mul_div_assoc]
      rw [hd, pow_two, sum_mul_sum, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
    _ ≤ _ := by nlinarith only [ha]

private noncomputable def low (X : ℕ) (c : ℝ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p => (p : ℝ) ≤ (X : ℝ)^c)

private noncomputable def high (X : ℕ) (c : ℝ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p => ¬ (p : ℝ) ≤ (X : ℝ)^c)

private theorem high_mass {X : ℕ} (hX : 2 ≤ X) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∑ p ∈ high X c, 1 / (p : ℝ)) ≤
      (1 + 2*halaszMertensConstant / Real.log 2) / c := by
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogle : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hXr
  have hband : high X c = mrtPrimeBand ((X : ℝ)^c) X := by
    ext p
    have h0 : 0 ≤ (X : ℝ)^c := by positivity
    constructor
    · intro hp
      obtain ⟨hp',hpc⟩ := mem_filter.mp hp
      obtain ⟨hpX,hpr⟩ := Nat.mem_primesLE.mp hp'
      unfold mrtPrimeBand
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨by simpa using hpX,hpr⟩,?_⟩
      intro h
      exact hpc ((Nat.le_floor_iff h0).mp (mem_Iic.mp (mem_filter.mp h).1))
    · intro hp
      obtain ⟨hpc,hpX⟩ := mrtPrimeBand_bounds h0 (Nat.cast_nonneg X) hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨by exact_mod_cast hpX,mrtPrimeBand_prime hp⟩,not_le.mpr hpc⟩
  have hm := PrimeSums.weighted_mertens
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) hc.le)
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) hc1)
  have hsum : (∑ p ∈ high X c, c*Real.log (X : ℝ) * (1/(p:ℝ))) ≤
      ∑ p ∈ high X c, Real.log (p:ℝ)/p := by
    apply sum_le_sum
    intro p hp
    have hp' := lt_of_not_ge (mem_filter.mp hp).2
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by positivity : 0 < (X : ℝ)) _) hp'.le
    rw [Real.log_rpow (by positivity : 0 < (X : ℝ))] at h
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  rw [← mul_sum, hband] at hsum
  rw [hband]
  apply (le_div_iff₀ hc).mpr
  apply (le_of_mul_le_mul_left ?_ hlog)
  have hb := (abs_le.mp hm).2
  rw [Real.log_rpow (by positivity : 0 < (X : ℝ))] at hb
  have hconst' : 2*halaszMertensConstant ≤
      (2*halaszMertensConstant / Real.log 2)*Real.log (X : ℝ) := by
    calc
      _ = (2*halaszMertensConstant / Real.log 2)*Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogle (by
        unfold halaszMertensConstant
        positivity)
  nlinarith only [hsum, hb, hconst', mul_nonneg hc.le hlog.le]

private theorem raw_moment {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (X J k : ℕ)
    (hcard : ∀ n ∈ Icc 1 X, (P.filter (· ∣ n)).card ≤ J) :
    (∑ n ∈ Icc 1 X, |additiveOn P a n|^(k+1)) ≤
      (J : ℝ)^k * ((X : ℝ) * ∑ p ∈ P, |a p|^(k+1)/(p : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (J : ℝ)^k * ∑ p ∈ P.filter (· ∣ n), |a p|^(k+1) := by
      apply sum_le_sum
      intro n hn
      rw [additiveOn_eq_sum_dvd hP a (mem_Icc.mp hn).1]
      exact ((pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _).trans
        (pow_sum_le_card_mul_sum_pow (fun _ _ => abs_nonneg _) k)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (hcard n hn)) _) (sum_nonneg (fun _ _ => by positivity)))
    _ = (J : ℝ)^k * ∑ p ∈ P, |a p|^(k+1) * ((X / p : ℕ) : ℝ) := by
      rw [← mul_sum]
      congr 1
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← mrt_count_multiples (hP p hp).pos, mul_sum]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ ≤ _ := by
      gcongr
      rw [mul_sum]
      exact sum_le_sum fun p hp => calc
        _ ≤ |a p|^(k+1) * ((X : ℝ)/p) :=
          mul_le_mul_of_nonneg_left (count_le X p) (by positivity)
        _ = _ := by ring

private theorem high_card {X k n : ℕ} (hX : 2 ≤ X) (hk : 0 < k)
    (hn : n ∈ Icc 1 X) :
    ((high X (1 / (k : ℝ))).filter (· ∣ n)).card ≤ k-1 := by
  let D := (high X (1 / (k : ℝ))).filter (· ∣ n)
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hD (p : ℕ) (hp : p ∈ D) : (X : ℝ)^(1 / (k : ℝ)) < (p : ℝ) :=
    lt_of_not_ge (mem_filter.mp (mem_filter.mp hp).1).2
  have hprod : (∏ p ∈ D, (p : ℝ)) ≤ X := by
    have hsub : D ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,
        hd, by have := (mem_Icc.mp hn).1; omega⟩
    have hd := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2
  by_cases hD0 : D.Nonempty
  · have hlt : ((X : ℝ)^(1 / (k : ℝ)))^D.card < ∏ p ∈ D, (p : ℝ) := by
      rw [← prod_const]
      exact prod_lt_prod_of_nonempty₀ (fun _ _ => Real.rpow_pos_of_pos (by positivity) _)
        hD hD0
    have ht := hlt.trans_le hprod
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (X : ℝ))] at ht
    have ht' : (X : ℝ)^(1/(k:ℝ)*(D.card:ℝ)) < (X : ℝ)^(1:ℝ) := by simpa using ht
    have he := (Real.rpow_lt_rpow_left_iff hXr).mp ht'
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hh : (D.card : ℝ) < k := by
      rw [one_div, inv_mul_eq_div] at he
      simpa using (div_lt_iff₀ hk').mp he
    exact Nat.le_sub_one_of_lt (Nat.cast_lt.mp hh)
  · change D.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hD0]

private theorem mean_sq (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (a : ℕ → ℝ) :
    (primeMeanOn P a)^2 ≤ primeVarianceOn P a * ∑ p ∈ P, 1 / (p : ℝ) := by
  have h := weighted_cauchy P hP a (fun p => 1/(p:ℝ))
  simp only [mul_one_div, primeMeanOn] at h ⊢
  convert h using 2
  apply sum_congr rfl
  intro p hp
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne'
  field_simp

private theorem moment_partition (X : ℕ) (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    truncatedAdditive X a n - primeMean X a =
      (additiveOn (low X c) a n - primeMeanOn (low X c) a) +
      (additiveOn (high X c) a n - primeMeanOn (high X c) a) := by
  have hm := sum_filter_add_sum_filter_not (Nat.primesLE X)
    (fun p => (p : ℝ) ≤ (X : ℝ)^c) (fun p => a p / (p : ℝ))
  have hz := additiveOn_partition (Nat.primesLE X) (fun p => (p : ℝ) ≤ (X : ℝ)^c) a n
  unfold truncatedAdditive primeMean primeMeanOn low high
  linarith only [hm, hz]

theorem turan_kubilius_second_moment :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ (X : ℕ), 1 ≤ X → ∀ a : ℕ → ℝ,
      (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X,
        (truncatedAdditive X a n - primeMean X a)^2 ≤ C2 * primeVariance X a := by
  let B := (1 + 2*halaszMertensConstant / Real.log 2) / (1/2 : ℝ)
  have hB : 0 ≤ B := by unfold B halaszMertensConstant; positivity
  refine ⟨8 + 4*(1+B), by linarith, ?_⟩
  intro X hX a
  rcases eq_or_lt_of_le hX with rfl | hX
  · simp [truncatedAdditive, primeMean, primeVariance, additiveOn, primeMeanOn, primeVarianceOn]
  let S := low X (1/2)
  let L := high X (1/2)
  have hS : S ⊆ Nat.primesLE X := filter_subset _ _
  have hL : L ⊆ Nat.primesLE X := filter_subset _ _
  have hP (P : Finset ℕ) (hsub : P ⊆ Nat.primesLE X) (p : ℕ) (hp : p ∈ P) :
      p.Prime := (Nat.mem_primesLE.mp (hsub hp)).2
  have hs := small_second (hP S hS) a
    (fun p hp => by simpa only [Real.sqrt_eq_rpow] using (mem_filter.mp hp).2)
  have hr := raw_moment (hP L hL) a X 1 1
    (fun n hn => high_card (k := 2) (by omega) (by decide) hn)
  have hm := (mean_sq L (fun p hp => (hP L hL p hp).pos) a).trans
    (mul_le_mul_of_nonneg_left (high_mass (X := X) (by omega)
      (c := 1/2) (by norm_num) (by norm_num)) (primeVarianceOn_nonneg L a))
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlarge : (∑ n ∈ Icc 1 X, (additiveOn L a n - primeMeanOn L a)^2) ≤
      2 * ((X : ℝ)*primeVarianceOn L a + (X : ℝ)*(primeVarianceOn L a*B)) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 X, 2*((additiveOn L a n)^2 + (primeMeanOn L a)^2) :=
        sum_le_sum (fun n _ => by nlinarith only [sq_nonneg (additiveOn L a n + primeMeanOn L a)])
      _ = 2*((∑ n ∈ Icc 1 X, (additiveOn L a n)^2) + (X : ℝ)*(primeMeanOn L a)^2) := by
        simp [← mul_sum, sum_add_distrib, Nat.card_Icc]
      _ ≤ _ := by
        have hraw : (∑ n ∈ Icc 1 X, (additiveOn L a n)^2) ≤
            (X : ℝ)*primeVarianceOn L a := by simpa [sq_abs, primeVarianceOn] using hr
        gcongr
  rw [one_div_mul_eq_div, div_le_iff₀ hx]
  calc
    _ ≤ 2*((∑ n ∈ Icc 1 X, (additiveOn S a n - primeMeanOn S a)^2) +
        ∑ n ∈ Icc 1 X, (additiveOn L a n - primeMeanOn L a)^2) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro n hn
      rw [moment_partition X (1/2)]
      nlinarith only [sq_nonneg ((additiveOn S a n - primeMeanOn S a) -
        (additiveOn L a n - primeMeanOn L a))]
    _ ≤ 2*(4*(X : ℝ)*primeVarianceOn S a +
        2*((X : ℝ)*primeVarianceOn L a + (X : ℝ)*(primeVarianceOn L a*B))) := by gcongr
    _ ≤ _ := by
      have h := primeVarianceOn_mono hS a
      have h' := primeVarianceOn_mono hL a
      change _ ≤ (8 + 4*(1+B))*primeVarianceOn (Nat.primesLE X) a * (X : ℝ)
      calc
        _ ≤ 2*(4*(X : ℝ)*primeVarianceOn (Nat.primesLE X) a +
            2*((X : ℝ)*primeVarianceOn (Nat.primesLE X) a +
              (X : ℝ)*(primeVarianceOn (Nat.primesLE X) a*B))) := by gcongr
        _ = _ := by ring

-- The subset weight is the independent Bernoulli law with success probability 1/p.
private noncomputable def bernoulli (P : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ D ∈ P.powerset, (∏ p ∈ P, if p ∈ D then 1/(p:ℝ) else 1 - 1/(p:ℝ)) * f D

private theorem bernoulli_congr {P : Finset ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ D ⊆ P, f D = g D) : bernoulli P f = bernoulli P g := by
  unfold bernoulli
  exact sum_congr rfl fun D hD => by rw [h D (mem_powerset.mp hD)]

private theorem bernoulli_insert {p : ℕ} {P : Finset ℕ} (hp : p ∉ P)
    (f : Finset ℕ → ℝ) :
    bernoulli (insert p P) f =
      (1 - 1/(p:ℝ))*bernoulli P f + (1/(p:ℝ))*bernoulli P (fun D => f (insert p D)) := by
  unfold bernoulli
  rw [sum_powerset_insert hp, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro D hD
    have hpD := notMem_mono (mem_powerset.mp hD) hp
    rw [prod_insert hp, ite_eq_right hpD, mul_assoc]
  · apply sum_congr rfl
    intro D hD
    rw [prod_insert hp, ite_eq_left (mem_insert_self _ _), mul_assoc]
    congr 2
    apply prod_congr rfl
    intro q hq
    simp [ne_of_mem_of_not_mem hq hp]

private theorem bernoulli_one (P : Finset ℕ) : bernoulli P (fun _ => 1) = 1 := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulli]
  | insert p P hp ih => rw [bernoulli_insert hp, ih]; ring

private theorem bernoulli_add (P : Finset ℕ) (f g : Finset ℕ → ℝ) :
    bernoulli P (fun D => f D + g D) = bernoulli P f + bernoulli P g := by
  simp only [bernoulli, mul_add, sum_add_distrib]

private theorem bernoulli_mul (P : Finset ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    bernoulli P (fun D => c * f D) = c * bernoulli P f := by
  unfold bernoulli
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem bernoulli_sum (P : Finset ℕ) {ι : Type*} (J : Finset ι)
    (f : ι → Finset ℕ → ℝ) :
    bernoulli P (fun D => ∑ j ∈ J, f j D) = ∑ j ∈ J, bernoulli P (f j) := by
  unfold bernoulli
  simp_rw [mul_sum]
  exact sum_comm

private theorem bernoulli_contains {P D : Finset ℕ} (hD : D ⊆ P) :
    bernoulli P (fun A => if D ⊆ A then 1 else 0) = ∏ p ∈ D, (1/(p:ℝ)) := by
  induction P using Finset.induction_on generalizing D with
  | empty =>
    have h : D = ∅ := subset_empty.mp hD
    simp [h, bernoulli]
  | insert p P hp ih =>
    rw [bernoulli_insert hp]
    by_cases hd : p ∈ D
    · have hsub : D.erase p ⊆ P := by
        intro q hq
        exact (mem_insert.mp (hD (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1
      have ha : bernoulli P (fun A => if D ⊆ A then 1 else 0) = 0 := by
        rw [bernoulli_congr (g := fun _ => 0) fun A hA =>
          ite_eq_right (fun h => hp (hA (h hd)))]
        simp [bernoulli]
      have hb : bernoulli P (fun A => if D ⊆ insert p A then 1 else 0) =
          bernoulli P (fun A => if D.erase p ⊆ A then 1 else 0) := by
        apply bernoulli_congr
        intro A hA
        have he : D ⊆ insert p A ↔ D.erase p ⊆ A := by
          nth_rw 1 [← insert_erase hd]
          exact insert_subset_insert_iff (notMem_erase _ _)
        simp only [he]
      rw [ha, hb, ih hsub, mul_zero, zero_add]
      conv_rhs => rw [← insert_erase hd, prod_insert (notMem_erase p D)]
    · have hsub : D ⊆ P := by
        intro q hq
        exact (mem_insert.mp (hD hq)).resolve_left (fun he => hd (he ▸ hq))
      have hb : bernoulli P (fun A => if D ⊆ insert p A then 1 else 0) =
          bernoulli P (fun A => if D ⊆ A then 1 else 0) := by
        apply bernoulli_congr
        intro A hA
        simp only [subset_insert_iff_of_notMem hd]
      rw [hb, ih hsub]
      ring

private noncomputable def bernCentered (P : Finset ℕ) (a : ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ p ∈ P, a p * ((if p ∈ D then 1 else 0) - 1/(p:ℝ))

private theorem bernCentered_insert {p : ℕ} {P D : Finset ℕ} (hp : p ∉ P)
    (hD : D ⊆ P) (a : ℕ → ℝ) :
    bernCentered (insert p P) a D = bernCentered P a D + a p * (-(1/(p:ℝ))) ∧
      bernCentered (insert p P) a (insert p D) =
        bernCentered P a D + a p * (1-1/(p:ℝ)) := by
  unfold bernCentered
  simp only [sum_insert hp, ite_eq_right (notMem_mono hD hp), mem_insert_self, ite_true, zero_sub]
  constructor
  · ring
  · have he : (∑ q ∈ P, a q * ((if q ∈ insert p D then 1 else 0) - 1/(q:ℝ))) =
        ∑ q ∈ P, a q * ((if q ∈ D then 1 else 0) - 1/(q:ℝ)) := by
      apply sum_congr rfl
      intro q hq
      simp [ne_of_mem_of_not_mem hq hp]
    rw [he, add_comm]

private theorem bernoulli_shift (P : Finset ℕ) (z : Finset ℕ → ℝ)
    (c : ℝ) (k : ℕ) :
    bernoulli P (fun D => (z D + c)^k) =
      ∑ j ∈ range (k+1), (k.choose j : ℝ) * c^(k-j) * bernoulli P (fun D => z D^j) := by
  simp_rw [add_pow]
  rw [bernoulli_sum]
  apply sum_congr rfl
  intro j hj
  rw [← bernoulli_mul]
  apply bernoulli_congr
  intro D hD
  ring

set_option maxHeartbeats 1000000 in
private theorem bernoulli_moments {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) :
    bernoulli P (bernCentered P a) = 0 ∧
      bernoulli P (fun D => (bernCentered P a D)^2) ≤ primeVarianceOn P a ∧
      bernoulli P (fun D => (bernCentered P a D)^4) ≤
        (∑ p ∈ P, (a p)^4/(p:ℝ)) + 3*(primeVarianceOn P a)^2 := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulli, bernCentered, primeVarianceOn]
  | insert p P hp ih =>
    obtain ⟨h1,h2,h4⟩ := ih (fun q hq => hP q (mem_insert_of_mem hq))
    let w : ℝ := 1/(p:ℝ)
    let u := a p * (-w)
    let v := a p * (1-w)
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hP p (mem_insert_self _ _)).one_lt.le
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
    have hshift (k : ℕ) : bernoulli (insert p P) (fun D => (bernCentered (insert p P) a D)^k) =
        (1-w)*bernoulli P (fun D => (bernCentered P a D+u)^k) +
          w*bernoulli P (fun D => (bernCentered P a D+v)^k) := by
      rw [bernoulli_insert hp]
      congr 1
      · congr 1
        exact bernoulli_congr fun D hD => by rw [(bernCentered_insert hp hD a).1]
      · congr 1
        exact bernoulli_congr fun D hD => by rw [(bernCentered_insert hp hD a).2]
    have hu : (1-w)*u + w*v = 0 := by dsimp [u,v]; ring
    have hsq : (1-w)*u^2 + w*v^2 ≤ (a p)^2*w := by
      dsimp [u,v]
      nlinarith only [sq_nonneg (a p*w)]
    have hfour : (1-w)*u^4 + w*v^4 ≤ (a p)^4*w := by
      have hterm (t : ℝ) (ht : |t| ≤ |a p|) : t^4 ≤ (a p)^2*t^2 := by
        have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
        simp only [sq_abs] at he
        nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg t)]
      have hu' : |u| ≤ |a p| := by
        rw [show u = a p * (-w) by rfl, abs_mul, abs_neg, abs_of_nonneg hw0]
        simpa using mul_le_mul_of_nonneg_left hw1 (abs_nonneg (a p))
      have hv' : |v| ≤ |a p| := by
        rw [show v = a p * (1-w) by rfl, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1)]
        simpa using mul_le_mul_of_nonneg_left (show 1-w ≤ 1 by linarith) (abs_nonneg (a p))
      have h := add_le_add (mul_le_mul_of_nonneg_left (hterm u hu') (sub_nonneg.mpr hw1))
        (mul_le_mul_of_nonneg_left (hterm v hv') hw0)
      nlinarith only [h, mul_le_mul_of_nonneg_left hsq (sq_nonneg (a p))]
    have hsq0 : 0 ≤ (1-w)*u^2+w*v^2 := by positivity
    have hv0 := primeVarianceOn_nonneg P a
    have hm1 := hshift 1
    simp_rw [pow_one] at hm1
    rw [bernoulli_add, bernoulli_add, h1] at hm1
    have hconst (c : ℝ) : bernoulli P (fun _ => c) = c := by
      simpa only [mul_one, bernoulli_one] using bernoulli_mul P c (fun _ => 1)
    rw [hconst, hconst, zero_add, zero_add, hu] at hm1
    refine ⟨hm1, ?_, ?_⟩
    · rw [hshift 2, bernoulli_shift, bernoulli_shift]
      norm_num [Finset.sum_range_succ, bernoulli_one, h1]
      rw [primeVarianceOn, sum_insert hp, ← primeVarianceOn]
      rw [div_eq_mul_one_div (a p ^ 2)]
      change _ ≤ (a p)^2*w + _
      nlinarith only [hsq, h2]
    · rw [hshift 4, bernoulli_shift, bernoulli_shift]
      norm_num [Finset.sum_range_succ, bernoulli_one, h1]
      rw [sum_insert hp, primeVarianceOn, sum_insert hp, ← primeVarianceOn]
      rw [div_eq_mul_one_div (a p ^ 4), div_eq_mul_one_div (a p ^ 2)]
      change _ ≤ (a p)^4*w + _ + 3*((a p)^2*w + _)^2
      have hcross := (mul_le_mul_of_nonneg_right h2 hsq0).trans
        (mul_le_mul_of_nonneg_left hsq hv0)
      have hcancel := congrArg (fun t : ℝ =>
        t * bernoulli P (fun D => (bernCentered P a D)^3)) hu
      norm_num [show Nat.choose 4 2 = 6 by decide]
      nlinarith only [h4, hfour, hcross, hcancel, sq_nonneg ((a p)^2*w)]

private theorem product_indicator (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime)
    {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ D, indicator p n) = indicator (∏ p ∈ D, p) n := by
  by_cases hd : ∀ p ∈ D, p ∣ n
  · have hsub : D ⊆ n.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hD p hp, hd p hp, hn.ne'⟩
    have hprod := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
    rw [show (∏ p ∈ D, indicator p n) = 1 from prod_eq_one fun p hp =>
      ite_eq_left (hd p hp)]
    exact (ite_eq_left hprod).symm
  · push Not at hd
    obtain ⟨p,hp,hnp⟩ := hd
    have hnd : ¬ (∏ q ∈ D, q) ∣ n :=
      fun h => hnp ((dvd_prod_of_mem id hp).trans h)
    rw [show indicator (∏ q ∈ D, q) n = 0 from ite_eq_right hnd]
    exact prod_eq_zero hp (ite_eq_right hnp)

-- Each term of the product expansion tests divisibility by a squarefree product.
private theorem averaged_center_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {ι : Type*} (J : Finset ι) (r : ι → ℕ) (hr : ∀ j ∈ J, r j ∈ P) (X : ℕ) :
    |(∑ n ∈ Icc 1 X, ∏ j ∈ J, centered (r j) n) -
      (X : ℝ)*bernoulli P (fun D => ∏ j ∈ J, ((if r j ∈ D then 1 else 0) -
        1/(r j : ℝ)))| ≤ (2 : ℝ)^J.card := by
  classical
  let c (U : Finset ι) : ℝ := ∏ j ∈ J \ U, -(1/(r j:ℝ))
  let d (U : Finset ι) : ℕ := ∏ p ∈ U.image r, p
  have hc (U : Finset ι) (hU : U ∈ J.powerset) : |c U| ≤ 1 := by
    unfold c
    rw [abs_prod]
    apply prod_le_one₀
    · intros; positivity
    · intro j hj
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1/(r j:ℝ))]
      have hpr := hP _ (hr j (mem_sdiff.mp hj).1)
      exact div_le_one_of_le₀ (by exact_mod_cast hpr.one_lt.le) (by positivity)
  have himg (U : Finset ι) (hU : U ∈ J.powerset) : U.image r ⊆ P := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hr j (mem_powerset.mp hU hj)
  have hpos (U : Finset ι) (hU : U ∈ J.powerset) : 0 < d U :=
    prod_pos fun p hp => (hP p (himg U hU hp)).pos
  have hx (n : ℕ) (hn : n ∈ Icc 1 X) :
      (∏ j ∈ J, centered (r j) n) =
        ∑ U ∈ J.powerset, c U * indicator (d U) n := by
    simp only [centered, sub_eq_add_neg, prod_add]
    apply sum_congr rfl
    intro U hU
    rw [← product_indicator (U.image r) (fun p hp => hP p (himg U hU hp))
      (mem_Icc.mp hn).1, mul_comm]
    congr 1
    by_cases h : ∀ j ∈ U, r j ∣ n
    · have h' (p : ℕ) (hp : p ∈ U.image r) : indicator p n = 1 := by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
        exact ite_eq_left (h j hj)
      rw [prod_eq_one (fun j hj => show indicator (r j) n = 1 from ite_eq_left (h j hj)),
        prod_eq_one h']
    · push Not at h
      obtain ⟨j,hj,hd⟩ := h
      rw [prod_eq_zero hj (show indicator (r j) n = 0 from ite_eq_right hd),
        prod_eq_zero (mem_image_of_mem _ hj) (show indicator (r j) n = 0 from ite_eq_right hd)]
  have hy (D : Finset ℕ) :
      (∏ j ∈ J, ((if r j ∈ D then 1 else 0) - 1/(r j : ℝ))) =
        ∑ U ∈ J.powerset, c U * (if U.image r ⊆ D then 1 else 0) := by
    simp only [sub_eq_add_neg, prod_add]
    apply sum_congr rfl
    intro U hU
    rw [mul_comm]
    congr 1
    by_cases h : U.image r ⊆ D
    · rw [ite_eq_left h, prod_eq_one fun j hj => ite_eq_left (h (mem_image_of_mem _ hj))]
    · rw [ite_eq_right h]
      have he : ∃ j ∈ U, r j ∉ D := by
        by_contra! he
        exact h (by intro p hp; obtain ⟨j,hj,rfl⟩ := mem_image.mp hp; exact he j hj)
      obtain ⟨j,hj,hd⟩ := he
      exact prod_eq_zero hj (ite_eq_right hd)
  have hn : (∑ n ∈ Icc 1 X, ∏ j ∈ J, centered (r j) n) =
      ∑ U ∈ J.powerset, c U * ((X/d U : ℕ) : ℝ) := by
    rw [sum_congr rfl hx, sum_comm]
    exact sum_congr rfl fun U hU => by
      rw [← mul_sum]
      exact congrArg (c U * ·) (mrt_count_multiples (hpos U hU) X)
  have hm : bernoulli P (fun D => ∏ j ∈ J,
      ((if r j ∈ D then 1 else 0) - 1/(r j : ℝ))) =
      ∑ U ∈ J.powerset, c U * (1/(d U : ℝ)) := by
    simp_rw [hy]
    rw [bernoulli_sum]
    apply sum_congr rfl
    intro U hU
    rw [bernoulli_mul, bernoulli_contains (himg U hU)]
    simp only [one_div, ← prod_inv_distrib, d, Nat.cast_prod]
  rw [hn, hm, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ U ∈ J.powerset,
        |c U * ((X / d U : ℕ) : ℝ) - (X : ℝ) * (c U * (1 / (d U : ℝ)))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ J.powerset, (1 : ℝ) := by
      apply sum_le_sum
      intro U hU
      have he : c U * ((X / d U : ℕ) : ℝ) - (X : ℝ) * (c U * (1 / (d U : ℝ))) =
          c U * (((X / d U : ℕ) : ℝ) - (X : ℝ)/(d U : ℝ)) := by ring
      rw [he, abs_mul]
      simpa using mul_le_mul (hc U hU) (floor_error X (d U)) (abs_nonneg _) (by norm_num)
    _ = _ := by simp [card_powerset]

private theorem small_fourth {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (X : ℕ) {K : ℝ} (ha : ∀ p ∈ P, |a p| ≤ K) :
    (∑ n ∈ Icc 1 X, (additiveOn P a n - primeMeanOn P a)^4) ≤
      (X : ℝ)*(K^2*primeVarianceOn P a + 3*(primeVarianceOn P a)^2) +
        16*K^4*(P.card : ℝ)^4 := by
  let J := Fintype.piFinset (fun _ : Fin 4 => P)
  let b (r : Fin 4 → ℕ) : ℝ := ∏ j, a (r j)
  let f (r : Fin 4 → ℕ) (n : ℕ) : ℝ := ∏ j, centered (r j) n
  let g (r : Fin 4 → ℕ) (D : Finset ℕ) : ℝ :=
    ∏ j, ((if r j ∈ D then 1 else 0) - 1/(r j:ℝ))
  have hJ (r : Fin 4 → ℕ) (hr : r ∈ J) (j : Fin 4) : r j ∈ P :=
    Fintype.mem_piFinset.mp hr j
  have hsum :
      (∑ n ∈ Icc 1 X, (additiveOn P a n - primeMeanOn P a)^4) =
        ∑ r ∈ J, b r * ∑ n ∈ Icc 1 X, f r n := by
    calc
      _ = ∑ n ∈ Icc 1 X, ∑ r ∈ J, b r * f r n := by
        apply sum_congr rfl
        intro n hn
        rw [centered_sum hP a (mem_Icc.mp hn).1, sum_pow']
        exact sum_congr rfl (fun r _ => prod_mul_distrib)
      _ = _ := by rw [sum_comm]; simp_rw [mul_sum]
  have hmodel : bernoulli P (fun D => (bernCentered P a D)^4) =
      ∑ r ∈ J, b r * bernoulli P (g r) := by
    have he (D : Finset ℕ) : (bernCentered P a D)^4 = ∑ r ∈ J, b r * g r D := by
      rw [bernCentered, sum_pow']
      exact sum_congr rfl (fun r _ => prod_mul_distrib)
    simp_rw [he, bernoulli_sum, bernoulli_mul]
  have herr :
      (∑ r ∈ J, b r * ∑ n ∈ Icc 1 X, f r n) -
        (X : ℝ)*bernoulli P (fun D => (bernCentered P a D)^4) ≤
          16*K^4*(P.card:ℝ)^4 := by
    rw [hmodel, mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ r ∈ J, (16*K^4) := by
        apply sum_le_sum
        intro r hr
        have he : |(∑ n ∈ Icc 1 X, f r n) - (X : ℝ)*bernoulli P (g r)| ≤ 16 := by
          norm_num [f, g] at ⊢
          have he' := averaged_center_product hP univ r (fun j _ => hJ r hr j) X
          norm_num at he'
          exact he'
        have hb : |b r| ≤ K^4 := by
          rw [show b r = ∏ j : Fin 4, a (r j) by rfl, abs_prod]
          have he : (∏ j : Fin 4, |a (r j)|) ≤ ∏ _j : Fin 4, K :=
            prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ha (r j) (hJ r hr j))
          simpa only [prod_const, card_univ, Fintype.card_fin] using he
        have eid : b r * (∑ n ∈ Icc 1 X, f r n) - (X : ℝ)*(b r*bernoulli P (g r)) =
            b r*((∑ n ∈ Icc 1 X, f r n) - (X : ℝ)*bernoulli P (g r)) := by ring
        rw [eid]
        apply (le_abs_self _).trans
        rw [abs_mul, mul_comm (16 : ℝ)]
        exact mul_le_mul hb he (abs_nonneg _) (by positivity)
      _ = _ := by
        simp [J]
        ring
  have hm := (bernoulli_moments hP a).2.2
  have hsum4 : (∑ p ∈ P, (a p)^4/(p:ℝ)) ≤ K^2*primeVarianceOn P a := by
    rw [primeVarianceOn, mul_sum]
    apply sum_le_sum
    intro p hp
    have hs := pow_le_pow_left₀ (abs_nonneg _) (ha p hp) 2
    rw [sq_abs] at hs
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (a p))]
  rw [hsum]
  linarith only [herr, mul_le_mul_of_nonneg_left
    (hm.trans (add_le_add_left hsum4 _)) (Nat.cast_nonneg X)]

private theorem quartic_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  nlinarith only [sq_nonneg (x-y), sq_nonneg (x+y), sq_nonneg (x^2-y^2),
    mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x+y)),
    mul_nonneg (sq_nonneg (x-y)) (by positivity : 0 ≤ 2*(x^2+y^2))]

theorem elliott_fourth_moment :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ {K ε : ℝ}, 0 ≤ K → 0 < ε →
      ∀ᶠ X : ℕ in Filter.atTop,
        ∀ a : ℕ → ℝ, (∀ p ∈ Nat.primesLE X, |a p| ≤ K) →
          (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X,
            (truncatedAdditive X a n - primeMean X a)^4 ≤
              C4 * (primeVariance X a ^ 2 + K ^ 2 * primeVariance X a) + ε := by
  -- The smaller cutoff leaves a power saving in the total floor error.
  let B := (1 + 2*halaszMertensConstant / Real.log 2) / (1/8 : ℝ)
  have hB : 0 ≤ B := by unfold B halaszMertensConstant; positivity
  refine ⟨32 + 64*(343+B^2), by positivity, ?_⟩
  intro K ε hK hε
  have hlim : Tendsto (fun X : ℕ => 128*K^4*(X:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).const_mul (128*K^4)
  filter_upwards [eventually_ge_atTop (2:ℕ), hlim.eventually (eventually_le_nhds hε)] with X hX he
  intro a ha
  let S := low X (1/8)
  let L := high X (1/8)
  have hS : S ⊆ Nat.primesLE X := filter_subset _ _
  have hL : L ⊆ Nat.primesLE X := filter_subset _ _
  have hP (P : Finset ℕ) (hsub : P ⊆ Nat.primesLE X) (p : ℕ) (hp : p ∈ P) :
      p.Prime := (Nat.mem_primesLE.mp (hsub hp)).2
  have hs := small_fourth (hP S hS) a X (fun p hp => ha p (hS hp))
  have hc : (S.card : ℝ) ≤ (X : ℝ)^(1/8:ℝ) := by
    have hcard : S.card ≤ ⌊(X : ℝ)^(1/8:ℝ)⌋₊ := by
      calc
        _ ≤ (Icc 1 ⌊(X : ℝ)^(1/8:ℝ)⌋₊).card :=
          card_le_card fun p hp => mem_Icc.mpr ⟨(hP S hS p hp).pos,
            Nat.le_floor (mem_filter.mp hp).2⟩
        _ = _ := by simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have herr : 128*K^4*(S.card:ℝ)^4 ≤ ε*(X:ℝ) := by
    calc
      _ ≤ 128*K^4*((X : ℝ)^(1/8:ℝ))^4 := by gcongr
      _ = (128*K^4*(X:ℝ)^(-(1/2:ℝ)))*(X:ℝ) := by
        rw [← Real.rpow_mul_natCast hx.le, mul_assoc (128*K^4), ← Real.rpow_one (X:ℝ)]
        nth_rw 2 [Real.rpow_one]
        rw [← Real.rpow_add hx]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right he hx.le
  have hr := raw_moment (hP L hL) a X 7 3
    (fun n hn => high_card (k := 8) hX (by decide) hn)
  have hraw : (∑ n ∈ Icc 1 X, (additiveOn L a n)^4) ≤
      343*((X:ℝ)*(K^2*primeVarianceOn L a)) := by
    have hh : (∑ p ∈ L, |a p|^(3+1)/(p:ℝ)) ≤ K^2*primeVarianceOn L a := by
      rw [primeVarianceOn, mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have h := pow_le_pow_left₀ (abs_nonneg _) (ha p (hL hp)) 2
      rw [sq_abs] at h
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (a p))
      rw [show (3+1:ℕ) = 2*2 by decide, pow_mul, sq_abs]
      nlinarith only [h']
    have hr' := hr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh hx.le) (by positivity : 0 ≤ (7:ℝ)^3))
    have habs (x : ℝ) : |x|^(3+1) = x^4 := by
      rw [show (3+1:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
    norm_num [habs] at hr'
    exact hr'
  have hm := (mean_sq L (fun p hp => (hP L hL p hp).pos) a).trans
    (mul_le_mul_of_nonneg_left (high_mass hX (c := 1/8) (by norm_num) (by norm_num))
      (primeVarianceOn_nonneg L a))
  have hm4 : (primeMeanOn L a)^4 ≤ (primeVarianceOn L a)^2*B^2 := by
    simpa only [show (4:ℕ) = 2*2 by decide, pow_mul, mul_pow] using
      pow_le_pow_left₀ (sq_nonneg (primeMeanOn L a)) hm 2
  have hlarge : (∑ n ∈ Icc 1 X, (additiveOn L a n - primeMeanOn L a)^4) ≤
      8*(343*((X:ℝ)*(K^2*primeVarianceOn L a)) +
        (X:ℝ)*((primeVarianceOn L a)^2*B^2)) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 X, 8*((additiveOn L a n)^4+(primeMeanOn L a)^4) := by
        apply sum_le_sum
        intro n hn
        have h := quartic_add (additiveOn L a n) (-primeMeanOn L a)
        rw [(by decide : Even (4:ℕ)).neg_pow] at h
        simpa only [sub_eq_add_neg] using h
      _ = 8*((∑ n ∈ Icc 1 X, (additiveOn L a n)^4)+(X:ℝ)*(primeMeanOn L a)^4) := by
        simp [← mul_sum, sum_add_distrib, Nat.card_Icc]
      _ ≤ _ := by gcongr
  rw [one_div_mul_eq_div, div_le_iff₀ hx]
  calc
    _ ≤ 8*((∑ n ∈ Icc 1 X, (additiveOn S a n - primeMeanOn S a)^4) +
        ∑ n ∈ Icc 1 X, (additiveOn L a n - primeMeanOn L a)^4) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro n hn
      rw [moment_partition X (1/8)]
      exact quartic_add _ _
    _ ≤ 8*((X:ℝ)*(K^2*primeVarianceOn S a+3*(primeVarianceOn S a)^2) +
        16*K^4*(S.card:ℝ)^4 +
        8*(343*((X:ℝ)*(K^2*primeVarianceOn L a)) +
          (X:ℝ)*((primeVarianceOn L a)^2*B^2))) := by gcongr
    _ ≤ _ := by
      have hS' := primeVarianceOn_mono hS a
      have hL' := primeVarianceOn_mono hL a
      change primeVarianceOn S a ≤ primeVariance X a at hS'
      change primeVarianceOn L a ≤ primeVariance X a at hL'
      have hV : 0 ≤ primeVariance X a := primeVarianceOn_nonneg _ _
      have hVS : (primeVarianceOn S a)^2 ≤ (primeVariance X a)^2 :=
        pow_le_pow_left₀ (primeVarianceOn_nonneg _ _) hS' 2
      have hVL : (primeVarianceOn L a)^2 ≤ (primeVariance X a)^2 :=
        pow_le_pow_left₀ (primeVarianceOn_nonneg _ _) hL' 2
      change _ ≤ ((32+64*(343+B^2))*((primeVariance X a)^2+K^2*primeVariance X a)+ε)*(X:ℝ)
      nlinarith only [herr,
        mul_le_mul_of_nonneg_left hS' (show 0 ≤ (X:ℝ)*K^2 by positivity),
        mul_le_mul_of_nonneg_left hL' (show 0 ≤ (X:ℝ)*K^2 by positivity),
        mul_le_mul_of_nonneg_left hVS hx.le,
        mul_le_mul_of_nonneg_left hVL (show 0 ≤ (X:ℝ)*B^2 by positivity),
        show 0 ≤ (X:ℝ)*(primeVariance X a)^2 by positivity,
        show 0 ≤ (X:ℝ)*B^2*K^2*primeVariance X a by positivity,
        show 0 ≤ (X:ℝ)*K^2*primeVariance X a by positivity]

end Moments

namespace RuzsaLowerBound

open OAI.JointDickman OAI.TwoPointCorrelations

noncomputable def logProj (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  (1 / Real.log (X : ℝ)) * ∑ p ∈ Nat.primesLE X, a p * Real.log (p : ℝ) / (p : ℝ)

private noncomputable def bilinear (P : Finset ℕ) (w : ℕ → ℝ)
    (k : ℕ → ℕ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, w p * w q * k p q * a p * a q

private theorem schur {P : Finset ℕ} {w v : ℕ → ℝ} {k : ℕ → ℕ → ℝ} {M : ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hv : ∀ p ∈ P, 0 < v p)
    (hk : ∀ p ∈ P, ∀ q ∈ P, 0 ≤ k p q)
    (hs : ∀ p q, k p q = k q p)
    (hr : ∀ p ∈ P, (∑ q ∈ P, w q * k p q * v q) ≤ M*v p) (a : ℕ → ℝ) :
    bilinear P w k a ≤ M * ∑ p ∈ P, w p * (a p)^2 := by
  let f (p q : ℕ) := (w p*(a p)^2/v p)*(w q*k p q*v q)
  have hpoint (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      w p*w q*k p q*a p*a q ≤ (f p q+f q p)/2 := by
    have h := mul_nonneg (show 0 ≤ w p*w q*k p q*v p*v q from by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw p hp) (hw q hq))
        (hk p hp q hq)) (hv p hp).le) (hv q hq).le)
      (sq_nonneg (a p/v p-a q/v q))
    have he : w p*w q*k p q*v p*v q*(a p/v p-a q/v q)^2 =
        f p q+f q p-2*(w p*w q*k p q*a p*a q) := by
      dsimp [f]
      rw [hs q p]
      field_simp [(hv p hp).ne', (hv q hq).ne']; ring
    rw [he] at h
    linarith only [h]
  unfold bilinear
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (f p q+f q p)/2 :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hpoint p q hp hq
    _ = ∑ p ∈ P, ∑ q ∈ P, f p q := by
      simp_rw [add_div, sum_add_distrib, ← sum_div]
      rw [sum_comm (f := fun p q => f q p)]
      ring
    _ = ∑ p ∈ P, (w p*(a p)^2/v p)*(∑ q ∈ P, w q*k p q*v q) := by
      simp_rw [mul_sum, f]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ (w p*(a p)^2/v p)*(M*v p) := mul_le_mul_of_nonneg_left (hr p hp)
          (div_nonneg (mul_nonneg (hw p hp) (sq_nonneg _)) (hv p hp).le)
        _ = _ := by field_simp [(hv p hp).ne']

private theorem bilinear_rank (P : Finset ℕ) (w v a : ℕ → ℝ) (c : ℝ) :
    bilinear P w (fun p q => c*v p*v q) a = c*(∑ p ∈ P, w p*v p*a p)^2 := by
  unfold bilinear
  rw [pow_two, sum_mul_sum, mul_sum]
  simp_rw [mul_sum]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => by ring

private theorem bilinear_sub (P : Finset ℕ) (w : ℕ → ℝ) (k m : ℕ → ℕ → ℝ) (a : ℕ → ℝ) :
    bilinear P w (fun p q => k p q - m p q) a =
      bilinear P w k a - bilinear P w m a := by
  simp only [bilinear, mul_sub, sub_mul, sum_sub_distrib]

private theorem bilinear_square (P : Finset ℕ) (w : ℕ → ℝ)
    (k : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (hs : ∀ p q, k p q = k q p) :
    (∑ p ∈ P, w p*(∑ q ∈ P, w q*k p q*a q)^2) =
      bilinear P w (fun p q => ∑ r ∈ P, w r*k p r*k q r) a := by
  let f (p q r : ℕ) := w p*(w q*k p q*a q)*(w r*k p r*a r)
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, f p q r := by
      apply sum_congr rfl
      intro p hp
      rw [pow_two, sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro q hq
      rw [mul_sum]
      exact sum_congr rfl fun r hr => by dsimp [f]; ring
    _ = ∑ q ∈ P, ∑ r ∈ P, ∑ p ∈ P, f p q r := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    _ = _ := by
      unfold bilinear
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun p _ => by
        dsimp [f]
        rw [hs p q, hs p r]
        ring

private theorem bilinear_le_energy (P : Finset ℕ) (w : ℕ → ℝ) (k : ℕ → ℕ → ℝ)
    (a : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hs : ∀ p q, k p q = k q p) :
    2*bilinear P w k a ≤ (∑ p ∈ P, w p*(a p)^2) +
      bilinear P w (fun p q => ∑ r ∈ P, w r*k p r*k q r) a := by
  rw [← bilinear_square P w k a hs]
  have he : bilinear P w k a = ∑ p ∈ P, w p*a p*(∑ q ∈ P, w q*k p q*a q) := by
    unfold bilinear
    simp_rw [mul_sum]
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => by ring
  rw [he, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := mul_nonneg (hw p hp) (sq_nonneg (a p - ∑ q ∈ P, w q*k p q*a q))
  nlinarith only [h]

private noncomputable def logCoordinate (X p : ℕ) : ℝ :=
  Real.log (p : ℝ) / Real.log (X : ℝ)

private def productTail (X p q : ℕ) : ℝ := if X < p*q then 1 else 0

private noncomputable def largeBase (X P₀ : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p => P₀ < p)

private theorem logCoordinate_bounds {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ Nat.primesLE X) :
    0 < logCoordinate X p ∧ logCoordinate X p ≤ 1 := by
  obtain ⟨hpX,hp⟩ := Nat.mem_primesLE.mp hp
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hpr : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨div_pos (Real.log_pos hpr) (Real.log_pos hx),
    (div_le_one (Real.log_pos hx)).mpr
      (Real.log_le_log (by positivity) (by exact_mod_cast hpX))⟩

private theorem weighted_tail {X : ℕ} {y : ℝ} (hy : 1 ≤ y) (hyX : y ≤ X) :
    |(∑ q ∈ (Nat.primesLE X).filter (fun q : ℕ => y < (q:ℝ)), Real.log (q:ℝ)/q) -
      (Real.log (X:ℝ)-Real.log y)| ≤ 2*halaszMertensConstant := by
  have he : (Nat.primesLE X).filter (fun q : ℕ => y < (q:ℝ)) = mrtPrimeBand y X := by
    ext q
    have h0 : 0 ≤ y := by linarith
    constructor
    · intro hq
      obtain ⟨hq',hqy⟩ := mem_filter.mp hq
      obtain ⟨hqX,hpr⟩ := Nat.mem_primesLE.mp hq'
      unfold mrtPrimeBand
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨by simpa using hqX,hpr⟩,?_⟩
      intro h
      exact (not_le.mpr hqy) ((Nat.le_floor_iff h0).mp (mem_Iic.mp (mem_filter.mp h).1))
    · intro hq
      obtain ⟨hqy,hqX⟩ := mrtPrimeBand_bounds h0 (Nat.cast_nonneg X) hq
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨by exact_mod_cast hqX,mrtPrimeBand_prime hq⟩,hqy⟩
  rw [he]
  exact PrimeSums.weighted_mertens hy hyX

private theorem tail_row {X P₀ p : ℕ} (hX : 2 ≤ X) (hP₀ : 2 ≤ P₀)
    (hp : p ∈ largeBase X P₀) :
    |(∑ q ∈ largeBase X P₀, (1/(q:ℝ))*productTail X p q*logCoordinate X q) *
      Real.log (X:ℝ) -
      (Real.log (X:ℝ)-Real.log (max (P₀:ℝ) ((X:ℝ)/p)))| ≤
        2*halaszMertensConstant := by
  obtain ⟨hmem,hpP⟩ := mem_filter.mp hp
  obtain ⟨hpX,hpr⟩ := Nat.mem_primesLE.mp hmem
  have hXr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_pos hXr
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
  have hP1 : (1:ℝ) ≤ P₀ := by exact_mod_cast (show 1 ≤ P₀ by omega)
  have hyX : max (P₀:ℝ) ((X:ℝ)/p) ≤ X :=
    max_le (by exact_mod_cast (hpP.le.trans hpX)) (div_le_self (by positivity) hp1)
  rw [sum_mul]
  have he : (∑ q ∈ largeBase X P₀, (1/(q:ℝ))*productTail X p q*logCoordinate X q *
        Real.log (X:ℝ)) =
      ∑ q ∈ (Nat.primesLE X).filter (fun q : ℕ => max (P₀:ℝ) ((X:ℝ)/p) < (q:ℝ)),
        Real.log (q:ℝ)/q := by
    have hfilter : (largeBase X P₀).filter (fun q => X < p*q) =
        (Nat.primesLE X).filter (fun q : ℕ => max (P₀:ℝ) ((X:ℝ)/p) < (q:ℝ)) := by
      ext q
      simp only [largeBase, mem_filter, max_lt_iff, div_lt_iff₀
        (show 0 < (p:ℝ) by positivity), mul_comm (q:ℝ) (p:ℝ)]
      norm_cast
      tauto
    rw [← hfilter, sum_filter]
    apply sum_congr rfl
    intro q hq
    unfold productTail logCoordinate
    split_ifs
    · field_simp [hlog.ne']
    · simp
  rw [he]
  exact weighted_tail (hP1.trans (le_max_left _ _)) hyX

private theorem tail_row_bounds {X P₀ : ℕ} (hX : 2 ≤ X) (hP₀ : 2 ≤ P₀)
    (hPlog : 200*halaszMertensConstant ≤ Real.log (P₀:ℝ))
    (hXlog : 10*(Real.log (P₀:ℝ)+2*halaszMertensConstant) ≤ Real.log (X:ℝ))
    {p : ℕ} (hp : p ∈ largeBase X P₀) :
    (9/10:ℝ)*logCoordinate X p ≤
      (∑ q ∈ largeBase X P₀, (1/(q:ℝ))*productTail X p q*logCoordinate X q) ∧
    (∑ q ∈ largeBase X P₀, (1/(q:ℝ))*productTail X p q*logCoordinate X q) ≤
      (101/100:ℝ)*logCoordinate X p := by
  obtain ⟨hpX,hppr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hp0 : (0:ℝ) < p := by exact_mod_cast hppr.pos
  have hXr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_pos hXr
  have hplog := Real.log_le_log (show 0 < (P₀:ℝ) by positivity)
    (by exact_mod_cast (mem_filter.mp hp).2.le : (P₀:ℝ) ≤ p)
  have hpXr : (p:ℝ) ≤ X := by exact_mod_cast hpX
  have hplogX := Real.log_le_log hp0 hpXr
  have hdiv := Real.log_div (show (X:ℝ) ≠ 0 by positivity) hp0.ne'
  obtain ⟨hl,hu⟩ := abs_le.mp (tail_row hX hP₀ hp)
  unfold logCoordinate at hl hu
  constructor
  · unfold logCoordinate
    rw [← mul_div_assoc, div_le_iff₀ hlog]
    by_cases he : (P₀:ℝ) ≤ (X:ℝ)/p
    · rw [max_eq_right he, hdiv] at hl
      linarith only [hl,hPlog,hplog,halaszMertensConstant_nonneg]
    · rw [max_eq_left (le_of_not_ge he)] at hl
      linarith only [hl,hXlog,hplogX]
  · unfold logCoordinate
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    have he := Real.log_le_log (div_pos (by positivity : 0 < (X:ℝ)) hp0)
      (le_max_right (P₀:ℝ) ((X:ℝ)/p))
    rw [hdiv] at he
    linarith only [he,hu,hPlog,hplog]

private theorem projection_mass {X P₀ : ℕ} (hX : 2 ≤ X) (hP₀ : (P₀:ℝ) ≤ Real.sqrt X)
    (hlog : 20*halaszMertensConstant ≤ Real.log (X:ℝ)) :
    (1/5:ℝ) ≤ ∑ p ∈ largeBase X P₀, (1/(p:ℝ))*(logCoordinate X p)^2 := by
  have hXr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hL := Real.log_pos hXr
  have hs : 1 ≤ Real.sqrt (X:ℝ) := Real.one_le_sqrt.mpr hXr.le
  have hsX : Real.sqrt (X:ℝ) ≤ X := by
    have he := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (X:ℝ))
    nlinarith only [he,Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)]
  have hslog : Real.log (Real.sqrt (X:ℝ)) = Real.log (X:ℝ)/2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity : 0 < (X:ℝ))]
    ring
  let Q := (Nat.primesLE X).filter (fun p : ℕ => Real.sqrt X < (p:ℝ))
  have hsub : Q ⊆ largeBase X P₀ := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
      by exact_mod_cast hP₀.trans_lt (mem_filter.mp hp).2⟩
  have hm := (abs_le.mp (weighted_tail hs hsX)).1
  rw [hslog] at hm
  have hQ : (2/5:ℝ) ≤ ∑ p ∈ Q, (1/(p:ℝ))*logCoordinate X p := by
    have he : (∑ p ∈ Q, (1/(p:ℝ))*logCoordinate X p)*Real.log (X:ℝ) =
        ∑ p ∈ Q, Real.log (p:ℝ)/p := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      unfold logCoordinate
      field_simp [hL.ne']
    apply (le_of_mul_le_mul_right ?_ hL)
    rw [he]
    linarith only [hm,hlog]
  calc
    _ ≤ (1/2:ℝ)*∑ p ∈ Q, (1/(p:ℝ))*logCoordinate X p := by linarith only [hQ]
    _ ≤ ∑ p ∈ Q, (1/(p:ℝ))*(logCoordinate X p)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have he := Real.log_le_log (show 0 < Real.sqrt (X:ℝ) by positivity)
        (mem_filter.mp hp).2.le
      rw [hslog] at he
      have hv : (1/2:ℝ) ≤ logCoordinate X p := (le_div_iff₀ hL).mpr (by linarith)
      have hpv := (logCoordinate_bounds hX (mem_filter.mp hp).1).1
      have h := mul_le_mul_of_nonneg_right hv hpv.le
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/(p:ℝ) by positivity)
      convert h' using 1 <;> ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

-- The square of the tail operator dominates a rank-one kernel in the log direction.
-- The remaining nonnegative symmetric kernel is controlled by its weighted row sums.
private theorem large_kernel {X P₀ : ℕ} (hX : 2 ≤ X) (hP₀ : 2 ≤ P₀)
    (hu : 200*halaszMertensConstant ≤ Real.log (P₀:ℝ))
    (hl : 10*(Real.log (P₀:ℝ)+2*halaszMertensConstant) ≤ Real.log (X:ℝ))
    (hsqrt : (P₀:ℝ) ≤ Real.sqrt X) (a : ℕ → ℝ) :
    bilinear (largeBase X P₀) (fun p => 1/(p:ℝ)) (productTail X) a ≤
      (19/20:ℝ)*primeVarianceOn (largeBase X P₀) a +
        (9/20:ℝ)*(∑ p ∈ largeBase X P₀, (1/(p:ℝ))*logCoordinate X p*a p)^2 := by
  let P := largeBase X P₀
  let w (p : ℕ) : ℝ := 1/(p:ℝ)
  let v := logCoordinate X
  let k := productTail X
  let m (p q : ℕ) : ℝ := ∑ r ∈ P, w r*k p r*k q r
  let b (p q : ℕ) : ℝ := m p q - (9/10:ℝ)*v p*v q
  have hv (p : ℕ) (hp : p ∈ P) : 0 < v p ∧ v p ≤ 1 :=
    logCoordinate_bounds hX (mem_filter.mp hp).1
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hk (p q : ℕ) : 0 ≤ k p q := by unfold k productTail; split_ifs <;> norm_num
  have hsym (p q : ℕ) : k p q = k q p := by simp [k, productTail, mul_comm p q]
  have hmsym (p q : ℕ) : m p q = m q p := by
    unfold m
    exact sum_congr rfl fun r hr => by ring
  have hlog : 20*halaszMertensConstant ≤ Real.log (X:ℝ) := by
    have h := Real.log_nonneg (show (1:ℝ) ≤ P₀ by exact_mod_cast (show 1 ≤ P₀ by omega))
    linarith only [hl,h]
  have hmass := projection_mass hX hsqrt hlog
  have hr (p : ℕ) (hp : p ∈ P) :
      (9/10:ℝ)*v p ≤ ∑ q ∈ P, w q*k p q*v q ∧
        (∑ q ∈ P, w q*k p q*v q) ≤ (101/100:ℝ)*v p :=
    tail_row_bounds hX hP₀ hu hl hp
  have hnonneg (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) : 0 ≤ b p q := by
    have hle (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hle : p ≤ q) :
        (9/10:ℝ)*v p*v q ≤ m p q := by
      calc
        _ ≤ (9/10:ℝ)*v p := by
          simpa using mul_le_mul_of_nonneg_left (hv q hq).2
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/10) (hv p hp).1.le)
        _ ≤ ∑ r ∈ P, w r*k p r*v r := (hr p hp).1
        _ ≤ _ := by
          apply sum_le_sum
          intro r hr
          by_cases h : X < p*r
          · have h' := h.trans_le (Nat.mul_le_mul_right r hle)
            dsimp [k, productTail]
            rw [ite_eq_left h, ite_eq_left h']
            exact mul_le_mul_of_nonneg_left (hv r hr).2 (by positivity)
          · simp [k, productTail, h]
    apply sub_nonneg.mpr
    rcases le_total p q with h | h
    · exact hle p q hp hq h
    · rw [hmsym p q, mul_right_comm]
      exact hle q p hq hp h
  have hrow (p : ℕ) (hp : p ∈ P) : (∑ q ∈ P, w q*b p q*v q) ≤ (9/10:ℝ)*v p := by
    have hm : (∑ q ∈ P, w q*m p q*v q) ≤ (101/100:ℝ)^2*v p := by
      calc
        _ = ∑ r ∈ P, w r*k p r*(∑ q ∈ P, w q*k r q*v q) := by
          simp_rw [m, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun r hr => sum_congr rfl fun q hq => by rw [hsym q r]; ring
        _ ≤ ∑ r ∈ P, w r*k p r*((101/100:ℝ)*v r) := by
          exact sum_le_sum fun r hrMem => mul_le_mul_of_nonneg_left (hr r hrMem).2 (mul_nonneg (hw r) (hk p r))
        _ = (101/100:ℝ)*(∑ r ∈ P, w r*k p r*v r) := by
          rw [mul_sum]
          exact sum_congr rfl fun r hr => by ring
        _ ≤ _ := by
          rw [pow_two, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hr p hp).2 (by norm_num)
    have he : (∑ q ∈ P, w q*b p q*v q) =
        (∑ q ∈ P, w q*m p q*v q) - (9/10:ℝ)*v p*(∑ q ∈ P, w q*(v q)^2) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun q hq => by dsimp [b]; ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/10) (hv p hp).1.le)
    nlinarith only [hm,h,(hv p hp).1]
  have hb := schur (fun p _ => hw p) (fun p hp => (hv p hp).1) hnonneg
    (fun p q => by dsimp [b]; rw [hmsym p q]; ring) hrow a
  have he : bilinear P w b a =
      bilinear P w m a - (9/10:ℝ)*(∑ p ∈ P, w p*v p*a p)^2 := by
    rw [show b = fun p q => m p q - (9/10:ℝ)*v p*v q by rfl, bilinear_sub, bilinear_rank]
  rw [he] at hb
  have h := bilinear_le_energy P w k a (fun p _ => hw p) hsym
  have hvsum : (∑ p ∈ P, w p*(a p)^2) = primeVarianceOn P a := by
    exact sum_congr rfl fun p hp => by dsimp [w]; ring
  change 2*bilinear P w k a ≤ (∑ p ∈ P, w p*(a p)^2) + bilinear P w m a at h
  rw [hvsum] at h hb
  linarith only [h,hb]

private noncomputable def reciprocalMass (X : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE X, 1/(p:ℝ)

private noncomputable def closePairs (X : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE X, ∑ q ∈ Nat.primesLE X, if p*q ≤ X then 1 else 0

private noncomputable def diagonal (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE X, (a p)^2/(p:ℝ)*(1-1/(p:ℝ))

private theorem centered_floor {p q X : ℕ} (hp : p.Prime) (hq : q.Prime) :
    |(∑ n ∈ Icc 1 X, Moments.centered p n * Moments.centered q n) -
      (if p = q then (X:ℝ)*(1/(p:ℝ))*(1-1/(p:ℝ))
       else -(X:ℝ)*(1/(p:ℝ))*(1/(q:ℝ))*productTail X p q)| ≤
      (if p = q ∨ p*q ≤ X then 1 else 0) + (1/(p:ℝ)) + (1/(q:ℝ)) := by
  rw [Moments.centered_pair hp hq]
  let e (r : ℕ) : ℝ := ((X/r:ℕ):ℝ) - (X:ℝ)/r
  let w (r : ℕ) : ℝ := 1/(r:ℝ)
  let r : ℝ := if p = q then e p else if p*q ≤ X then e (p*q) else 0
  have he : (↑(X / (if p = q then p else p*q) : ℕ) -
        w q * ↑(X / p : ℕ) - w p * ↑(X / q : ℕ) + (X:ℝ)*(w p*w q)) -
      (if p = q then (X:ℝ)*w p*(1-w p) else -(X:ℝ)*w p*w q*productTail X p q) =
      r - w q*e p - w p*e q := by
    by_cases hpq : p = q
    · subst q
      simp only [r, ite_eq_left rfl]
      dsimp [e,w]
      ring
    · by_cases h : p*q ≤ X
      · simp only [r, ite_eq_right hpq, ite_eq_left h, productTail, ite_eq_right (not_lt.mpr h)]
        dsimp [e,w]
        push_cast
        ring
      · have hh := lt_of_not_ge h
        rw [ite_eq_right hpq, ite_eq_right hpq, Nat.div_eq_of_lt hh]
        simp only [r, ite_eq_right hpq, ite_eq_right h, productTail, ite_eq_left hh]
        dsimp [e,w]
        ring
  change |_ - _| ≤ _
  rw [he]
  have hr : |r| ≤ (if p = q ∨ p*q ≤ X then 1 else 0) := by
    by_cases he' : p = q
    · rw [show r = e p by simp [r,he'], ite_eq_left (Or.inl he')]
      exact Moments.floor_error _ _
    · by_cases h : p*q ≤ X
      · rw [show r = e (p*q) by simp [r,he',h], ite_eq_left (Or.inr h)]
        exact Moments.floor_error _ _
      · simp [r,he',h]
  have hw (t : ℕ) : 0 ≤ w t := by dsimp [w]; positivity
  have hm (t s : ℕ) : |w t*e s| ≤ w t := by
    rw [abs_mul, abs_of_nonneg (hw t)]
    simpa using mul_le_mul_of_nonneg_left (Moments.floor_error X s) (hw t)
  calc
    _ ≤ |r| + |w q*e p| + |w p*e q| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by have h := add_le_add (add_le_add hr (hm q p)) (hm p q); dsimp [w] at h; linarith only [h]

private theorem second_model {X : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (a : ℕ → ℝ) (ha : ∀ p ∈ Nat.primesLE X, |a p| ≤ K) :
    (X:ℝ)*(diagonal X a - bilinear (Nat.primesLE X) (fun p => 1/(p:ℝ)) (productTail X) a) -
      K^2*((((Nat.primesLE X).card:ℝ))*(1+2*reciprocalMass X)+closePairs X) ≤
      ∑ n ∈ Icc 1 X, (truncatedAdditive X a n - primeMean X a)^2 := by
  let P := Nat.primesLE X
  let w (p : ℕ) : ℝ := 1/(p:ℝ)
  let d (p : ℕ) : ℝ := (a p)^2/(p:ℝ)*(1-w p)
  let b (p q : ℕ) : ℝ := w p*w q*productTail X p q*a p*a q
  let E (p q : ℕ) : ℝ := (if p=q then 1 else 0) + (if p*q ≤ X then 1 else 0) + w p + w q
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp hp).2
  change _ ≤ ∑ n ∈ Icc 1 X, (additiveOn P a n - primeMeanOn P a)^2
  rw [Moments.second_expand hP]
  have hpoint (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      (X:ℝ)*((if p=q then d p else 0)-b p q) - K^2*E p q ≤
        a p*a q*∑ n ∈ Icc 1 X, Moments.centered p n*Moments.centered q n := by
    let T : ℝ := ∑ n ∈ Icc 1 X, Moments.centered p n*Moments.centered q n
    let M : ℝ := if p = q then (X:ℝ)*w p*(1-w p)
      else -(X:ℝ)*w p*w q*productTail X p q
    have he := centered_floor (X := X) (hP p hp) (hP q hq)
    have hE : (if p = q ∨ p*q ≤ X then (1:ℝ) else 0) + w p + w q ≤ E p q := by
      dsimp [E]
      by_cases heq : p=q
      · rw [ite_eq_left (Or.inl heq), ite_eq_left heq]
        split_ifs <;> linarith
      · by_cases h : p*q≤X <;> simp [heq,h]
    have hh : |a p*a q*(T-M)| ≤ K^2*E p q := by
      rw [abs_mul, abs_mul, pow_two]
      exact mul_le_mul (mul_le_mul (ha p hp) (ha q hq) (abs_nonneg _) hK)
        (he.trans hE) (abs_nonneg _) (mul_nonneg hK hK)
    have hm : (X:ℝ)*((if p=q then d p else 0)-b p q) ≤ a p*a q*M := by
      unfold M
      by_cases h : p=q
      · subst q
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hk : 0 ≤ productTail X p p := by unfold productTail; split_ifs <;> norm_num
        have hb : 0 ≤ b p p := by
          dsimp [b]
          rw [mul_assoc (w p*w p*productTail X p p), ← pow_two]
          exact mul_nonneg (mul_nonneg (by dsimp [w]; positivity) hk) (mul_self_nonneg _)
        have hd : (X:ℝ)*d p = a p*a p*((X:ℝ)*w p*(1-w p)) := by dsimp [d,w]; ring
        rw [← hd]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hb) (Nat.cast_nonneg X)
      · rw [ite_eq_right h, ite_eq_right h]
        dsimp [b]
        ring_nf
        exact le_rfl
    have hlow := (abs_le.mp hh).1
    change _ ≤ a p*a q*T
    linarith only [hlow,hm]
  have hsum := sum_le_sum (fun p hp => sum_le_sum fun q hq => hpoint p q hp hq)
  refine le_trans ?_ hsum
  have hdiag : (∑ p ∈ P, ∑ q ∈ P, if p=q then d p else 0) = diagonal X a := by
    apply sum_congr rfl
    intro p hp
    simp [hp,d,w]
  have hErr : (∑ p ∈ P, ∑ q ∈ P, E p q) =
      (P.card:ℝ)*(1+2*reciprocalMass X)+closePairs X := by
    simp_rw [E, sum_add_distrib]
    have h₁ : (∑ p ∈ P, ∑ q ∈ P, if p=q then (1:ℝ) else 0) = (P.card:ℝ) := by
      calc
        _ = ∑ _p ∈ P, (1:ℝ) := sum_congr rfl fun p hp => by simp [hp]
        _ = _ := by simp
    rw [h₁]
    change _ + closePairs X + _ + _ = _
    simp_rw [sum_const, nsmul_eq_mul, ← mul_sum]
    change _ + _ + (P.card:ℝ)*reciprocalMass X + (P.card:ℝ)*reciprocalMass X = _
    ring
  simp_rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
  change _ ≤ (X:ℝ)*((∑ p ∈ P, ∑ q ∈ P, if p=q then d p else 0) -
      bilinear P w (productTail X) a) - K^2*(∑ p ∈ P, ∑ q ∈ P, E p q)
  rw [hdiag,hErr]

private theorem close_pairs_bound {X : ℕ} (hX : 4 ≤ X) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C*x/Real.log x) :
    closePairs X ≤ (4*C*(X:ℝ)/Real.log (X:ℝ))*reciprocalMass X := by
  let P := Nat.primesLE X
  let S := P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt X)
  let f (p q : ℕ) : ℝ := if p*q ≤ X then 1 else 0
  have hXr : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hlog := Real.log_pos (show (1:ℝ) < X by linarith)
  have hXs : (2:ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsmall (p : ℕ) (hp : p ∈ S) :
      (∑ q ∈ P, f p q) ≤ (2*C*(X:ℝ)/Real.log (X:ℝ))*(1/(p:ℝ)) := by
    obtain ⟨hp',hps⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp').2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hXs' : Real.sqrt (X:ℝ) ≤ (X:ℝ)/p := (le_div_iff₀ hp0).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hps (Real.sqrt_nonneg (X:ℝ)),
        Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)])
    have hhalf : Real.log (X:ℝ)/2 ≤ Real.log ((X:ℝ)/p) := by
      have hh := Real.log_le_log (show 0 < Real.sqrt (X:ℝ) by positivity) hXs'
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity : 0 < (X:ℝ))] at hh
      linarith only [hh]
    calc
      _ = ((P.filter (fun q => p*q ≤ X)).card:ℝ) := by rw [← sum_filter]; simp
      _ ≤ (Nat.primeCounting ⌊(X:ℝ)/p⌋₊:ℝ) := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        apply Nat.cast_le.mpr
        apply card_le_card
        intro q hq
        obtain ⟨hq',hpq⟩ := mem_filter.mp hq
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((le_div_iff₀ hp0).mpr (by
          rw [mul_comm]; exact_mod_cast hpq)),(Nat.mem_primesLE.mp hq').2⟩
      _ ≤ C*((X:ℝ)/p)/Real.log ((X:ℝ)/p) := hc _ (hXs.trans hXs')
      _ ≤ C*((X:ℝ)/p)/(Real.log (X:ℝ)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = _ := by ring
  have htwo : closePairs X ≤ 2*(∑ p ∈ S, ∑ q ∈ P, f p q) := by
    have hpoint (p q : ℕ) : f p q ≤
        (if (p:ℝ) ≤ Real.sqrt X then f p q else 0) +
        (if (q:ℝ) ≤ Real.sqrt X then f p q else 0) := by
      by_cases h : p*q ≤ X
      · have h' : (p:ℝ) ≤ Real.sqrt X ∨ (q:ℝ) ≤ Real.sqrt X := by
          by_contra! hh
          have hmul := mul_lt_mul'' hh.1 hh.2
            (Real.sqrt_nonneg (X:ℝ)) (Real.sqrt_nonneg (X:ℝ))
          have hx : (p:ℝ)*(q:ℝ) ≤ X := by exact_mod_cast h
          nlinarith only [hmul,hx,Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)]
        rcases h' with hp | hq
        · simp [f,h,hp]; split_ifs <;> norm_num
        · simp [f,h,hq]; split_ifs <;> norm_num
      · simp [f,h]
    calc
      closePairs X ≤ ∑ p ∈ P, ∑ q ∈ P,
          ((if (p:ℝ) ≤ Real.sqrt X then f p q else 0) +
            (if (q:ℝ) ≤ Real.sqrt X then f p q else 0)) :=
        sum_le_sum fun p _ => sum_le_sum fun q _ => hpoint p q
      _ = _ := by
        simp_rw [sum_add_distrib]
        have hp : (∑ p ∈ P, ∑ q ∈ P, if (p:ℝ) ≤ Real.sqrt X then f p q else 0) =
            ∑ p ∈ S, ∑ q ∈ P, f p q := by
          rw [sum_filter]
          exact sum_congr rfl fun p hp => by split_ifs <;> simp
        have hq : (∑ p ∈ P, ∑ q ∈ P, if (q:ℝ) ≤ Real.sqrt X then f p q else 0) =
            ∑ p ∈ S, ∑ q ∈ P, f p q := by
          rw [sum_comm, ← hp]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp [f,mul_comm p q]
        rw [hp,hq]
        ring
  calc
    _ ≤ _ := htwo
    _ ≤ 2*(∑ p ∈ S, (2*C*(X:ℝ)/Real.log (X:ℝ))*(1/(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hsmall) (by norm_num)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc]
      have he : (2:ℝ)*(2*C*(X:ℝ)/Real.log (X:ℝ)) = 4*C*(X:ℝ)/Real.log (X:ℝ) := by ring
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private theorem counting_errors {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      ((Nat.primesLE X).card:ℝ)/(X:ℝ) ≤ η ∧
      (((Nat.primesLE X).card:ℝ)*(1+2*reciprocalMass X)+closePairs X)/(X:ℝ) ≤ η := by
  obtain ⟨C,hC,hc⟩ := PrimeSums.chebyshev
  obtain ⟨D,hD⟩ := OAI.TwoPointCorrelations.primeReciprocalInput
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht₁ : Tendsto (fun X : ℕ => C/Real.log (X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have ht₂ : Tendsto (fun X : ℕ => Real.log (Real.log (X:ℝ))/Real.log (X:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp hlog
  have ht₃ : Tendsto (fun X : ℕ => C*(1+6*D)/Real.log (X:ℝ) +
      (6*C)*(Real.log (Real.log (X:ℝ))/Real.log (X:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).add (ht₂.const_mul (6*C))
  filter_upwards [eventually_ge_atTop (4:ℕ), ht₁.eventually (eventually_le_nhds hη),
    ht₃.eventually (eventually_le_nhds hη)] with X hX ht₁ ht₃
  have hXr : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0:ℝ) < X := by linarith
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by linarith)
  have hc' := hc (X:ℝ) (by linarith)
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting] at hc'
  have hmass : reciprocalMass X ≤ Real.log (Real.log (X:ℝ))+D := by
    have hs : sievePrimesUpTo (X:ℝ) = Nat.primesLE X := by
      ext p
      simp [sievePrimesUpTo, Nat.mem_primesLE]
    have hh := (abs_le.mp (hD (X:ℝ) (by linarith))).2
    rw [hs] at hh
    unfold reciprocalMass
    linarith only [hh]
  have hmass0 : 0 ≤ reciprocalMass X := sum_nonneg fun _ _ => by positivity
  refine ⟨?_,?_⟩
  · apply le_trans _ ht₁
    apply (div_le_iff₀ hX0).mpr
    convert hc' using 1; ring
  · apply le_trans _ ht₃
    calc
      _ ≤ (((C*(X:ℝ)/Real.log (X:ℝ))*(1+2*reciprocalMass X)) +
          (4*C*(X:ℝ)/Real.log (X:ℝ))*reciprocalMass X)/(X:ℝ) := by
        apply div_le_div_of_nonneg_right _ hX0.le
        exact add_le_add (mul_le_mul_of_nonneg_right hc' (by positivity))
          (close_pairs_bound hX hC hc)
      _ = (C/Real.log (X:ℝ))*(1+6*reciprocalMass X) := by
        field_simp [hX0.ne',hL.ne']; ring
      _ ≤ _ := by
        calc
          _ ≤ (C/Real.log (X:ℝ))*(1+6*(Real.log (Real.log (X:ℝ))+D)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hmass]) (by positivity)
          _ = _ := by ring

private def smallBase (X P₀ : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p => ¬ P₀ < p)

private theorem smallBase_card (X P₀ : ℕ) : (smallBase X P₀).card ≤ P₀ := by
  calc
    _ ≤ (Icc 1 P₀).card := card_le_card fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_le,
        Nat.le_of_not_gt (mem_filter.mp hp).2⟩
    _ = _ := by simp [Nat.card_Icc]

set_option maxHeartbeats 1000000 in
private theorem removed_kernel {X P₀ : ℕ} (hX : 2 ≤ X) {K : ℝ} (hK : 0 ≤ K)
    (a : ℕ → ℝ) (ha : ∀ p ∈ Nat.primesLE X, |a p| ≤ K) :
    bilinear (Nat.primesLE X) (fun p => 1/(p:ℝ)) (productTail X) a ≤
      bilinear (largeBase X P₀) (fun p => 1/(p:ℝ)) (productTail X) a +
        2*K^2*(P₀:ℝ)^2*(((Nat.primesLE X).card:ℝ)/(X:ℝ)) := by
  let P := Nat.primesLE X
  let b (p q : ℕ) := (1/(p:ℝ))*(1/(q:ℝ))*productTail X p q*a p*a q
  let E := K^2*(P₀:ℝ)/(X:ℝ)
  have hE : 0 ≤ E := by positivity
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hsmall (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) (h : p ≤ P₀) : b p q ≤ E := by
    by_cases he : X < p*q
    · have hpR : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      have hq0 : (0:ℝ) < q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.pos
      have h₁ : 1/(p:ℝ) ≤ 1 := div_le_one_of_le₀ hpR (by positivity)
      have h₂ : 1/(q:ℝ) ≤ (P₀:ℝ)/(X:ℝ) := by
        apply (div_le_div_iff₀ hq0 hx).mpr
        simp only [one_mul]
        have hh : (X:ℝ) ≤ (p:ℝ)*q := by exact_mod_cast he.le
        exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hq0.le)
      apply (le_abs_self _).trans
      simp only [b, productTail, ite_eq_left he, mul_one, abs_mul,
        abs_of_nonneg (show 0 ≤ 1/(p:ℝ) by positivity),
        abs_of_nonneg (show 0 ≤ 1/(q:ℝ) by positivity)]
      have hcost := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by norm_num))
        (mul_le_mul (ha p hp) (ha q hq) (abs_nonneg _) hK)
        (by positivity) (by positivity : 0 ≤ 1*((P₀:ℝ)/(X:ℝ)))
      change _ ≤ K^2*(P₀:ℝ)/(X:ℝ)
      convert hcost using 1 <;> ring
    · simp [b,productTail,he,hE]
  have hsym (p q : ℕ) : b p q = b q p := by
    have he : productTail X p q = productTail X q p := by simp [productTail,mul_comm p q]
    dsimp [b]
    rw [he]
    ring
  have hpoint (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      b p q ≤ (if P₀ < p ∧ P₀ < q then b p q else 0) +
        ((if ¬ P₀ < p then E else 0)+(if ¬ P₀ < q then E else 0)) := by
    by_cases h₁ : P₀ < p <;> by_cases h₂ : P₀ < q
    · simp [h₁,h₂]
    · simpa [h₁,h₂] using (hsym p q).trans_le (hsmall q p hq hp (Nat.le_of_not_gt h₂))
    · simpa [h₁,h₂] using hsmall p q hp hq (Nat.le_of_not_gt h₁)
    · simpa [h₁,h₂] using (hsmall p q hp hq (Nat.le_of_not_gt h₁)).trans (by linarith only [hE])
  have hbig : (∑ p ∈ P, ∑ q ∈ P, if P₀ < p ∧ P₀ < q then b p q else 0) =
      bilinear (largeBase X P₀) (fun p => 1/(p:ℝ)) (productTail X) a := by
    simp only [bilinear, largeBase, sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : P₀ < p <;> simp [h,b,P]
  have houter : (∑ p ∈ P, ∑ _q ∈ P, if ¬ P₀ < p then E else 0) =
      (P.card:ℝ)*((smallBase X P₀).card:ℝ)*E := by
    simp_rw [sum_const, nsmul_eq_mul, ← mul_sum]
    rw [← sum_filter]
    simp [smallBase,P,mul_assoc]
  have hinner : (∑ _p ∈ P, ∑ q ∈ P, if ¬ P₀ < q then E else 0) =
      (P.card:ℝ)*((smallBase X P₀).card:ℝ)*E := by
    rw [sum_comm, houter]
  have hsum := sum_le_sum (fun p hp => sum_le_sum fun q hq => hpoint p q hp hq)
  simp_rw [sum_add_distrib] at hsum
  rw [hbig,houter,hinner] at hsum
  apply hsum.trans
  have hc : ((smallBase X P₀).card:ℝ) ≤ P₀ := by exact_mod_cast smallBase_card X P₀
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg P.card)) hE
  calc
    _ ≤ bilinear (largeBase X P₀) (fun p => 1/(p:ℝ)) (productTail X) a +
        ((P.card:ℝ)*(P₀:ℝ)*E + (P.card:ℝ)*(P₀:ℝ)*E) :=
      (add_le_add le_rfl (add_le_add hh hh))
    _ = bilinear (largeBase X P₀) (fun p => 1/(p:ℝ)) (productTail X) a +
        2*K^2*(P₀:ℝ)^2*((P.card:ℝ)/(X:ℝ)) := by
      dsimp only [E]
      ring

private theorem diagonal_bound {X P₀ : ℕ} (hP₀ : 100 ≤ P₀) (a : ℕ → ℝ) :
    (1/2:ℝ)*primeVarianceOn (smallBase X P₀) a +
      (99/100:ℝ)*primeVarianceOn (largeBase X P₀) a ≤ diagonal X a := by
  unfold diagonal
  rw [← sum_filter_add_sum_filter_not (Nat.primesLE X) (fun p => P₀ < p)]
  rw [add_comm ((1/2:ℝ)*primeVarianceOn (smallBase X P₀) a)]
  apply add_le_add
  · rw [primeVarianceOn, mul_sum]
    apply sum_le_sum
    intro p hp
    have hp100 : (100:ℝ) ≤ p := by
      exact_mod_cast hP₀.trans (mem_filter.mp hp).2.le
    have h : 1/(p:ℝ) ≤ 1/100 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp100
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (a p)^2/(p:ℝ) by positivity)]
  · rw [primeVarianceOn, mul_sum]
    apply sum_le_sum
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    have h : 1/(p:ℝ) ≤ 1/2 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (a p)^2/(p:ℝ) by positivity)]

private theorem projection_comparison {X P₀ : ℕ} (hX : 2 ≤ X) {K : ℝ} (hK : 0 ≤ K)
    (a : ℕ → ℝ) (ha : ∀ p ∈ Nat.primesLE X, |a p| ≤ K) :
    (∑ p ∈ largeBase X P₀, (1/(p:ℝ))*logCoordinate X p*a p)^2 ≤
      2*(logProj X a)^2 + 2*(K*(P₀:ℝ)/Real.log (X:ℝ))^2 := by
  let z (p : ℕ) := (1/(p:ℝ))*logCoordinate X p*a p
  have hXr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hL := Real.log_pos hXr
  have hproj : logProj X a = ∑ p ∈ Nat.primesLE X, z p := by
    unfold logProj
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by dsimp [z,logCoordinate]; ring
  have hsum := sum_filter_add_sum_filter_not (Nat.primesLE X) (fun p => P₀ < p) z
  have hsmall : |∑ p ∈ smallBase X P₀, z p| ≤ K*(P₀:ℝ)/Real.log (X:ℝ) := by
    calc
      _ ≤ ∑ p ∈ smallBase X P₀, |z p| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ smallBase X P₀, K/Real.log (X:ℝ) := by
        apply sum_le_sum
        intro p hp
        have hp' := (mem_filter.mp hp).1
        have hpr := (Nat.mem_primesLE.mp hp').2
        have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
        have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
        have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp1
        have hlog : Real.log (p:ℝ) ≤ (p:ℝ) := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
        have hratio : Real.log (p:ℝ)/(p:ℝ) ≤ 1 := (div_le_one hp0).mpr hlog
        have hdiv : (1/(p:ℝ))*logCoordinate X p ≤ 1/Real.log (X:ℝ) := by
          calc
            _ = (Real.log (p:ℝ)/(p:ℝ))/Real.log (X:ℝ) := by
              unfold logCoordinate
              ring
            _ ≤ _ := div_le_div_of_nonneg_right hratio hL.le
        dsimp [z]
        have hpos : 0 ≤ (1/(p:ℝ))*logCoordinate X p :=
          mul_nonneg (by positivity) (div_nonneg hl hL.le)
        rw [abs_mul, abs_of_nonneg hpos]
        have h := mul_le_mul hdiv (ha p hp') (abs_nonneg _) (by positivity : 0 ≤ 1/Real.log (X:ℝ))
        simpa [div_eq_mul_inv, mul_comm] using h
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right
          (show ((smallBase X P₀).card:ℝ) ≤ P₀ by exact_mod_cast smallBase_card X P₀)
          (show 0 ≤ K/Real.log (X:ℝ) by positivity)
        convert h using 1; ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  rw [sq_abs] at hsq
  change _ + _ = _ at hsum
  rw [← hproj] at hsum
  have he : (∑ p ∈ largeBase X P₀, z p) = logProj X a - ∑ p ∈ smallBase X P₀, z p := by
    change (∑ p ∈ (Nat.primesLE X).filter (fun p => P₀ < p), z p) =
      logProj X a - ∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ P₀ < p), z p
    linarith only [hsum]
  change (∑ p ∈ largeBase X P₀, z p)^2 ≤ _
  rw [he]
  nlinarith only [hsq, sq_nonneg (logProj X a + ∑ p ∈ smallBase X P₀, z p)]

theorem ruzsa_variance_lower_bound :
    ∃ c0 C0 : ℝ, 0 < c0 ∧ 0 < C0 ∧ ∀ {K ε : ℝ}, 0 ≤ K → 0 < ε →
      ∀ᶠ X : ℕ in Filter.atTop,
        ∀ a : ℕ → ℝ, (∀ p ∈ Nat.primesLE X, |a p| ≤ K) →
          c0 * primeVariance X a - C0 * (logProj X a)^2 - ε ≤
            (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X,
              (truncatedAdditive X a n - primeMean X a)^2 := by
  refine ⟨1/25,1,by norm_num,by norm_num,?_⟩
  intro K ε hK hε
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨P₀,hP₀,hu⟩ : ∃ P₀ : ℕ, 100 ≤ P₀ ∧
      200*halaszMertensConstant ≤ Real.log (P₀:ℝ) :=
    ((eventually_ge_atTop (100:ℕ)).and (ht.eventually
      (eventually_ge_atTop (200*halaszMertensConstant)))).exists
  let A := 1+K^2+2*K^2*(P₀:ℝ)^2
  have hA : 0 < A := by unfold A; positivity
  let η := ε/(4*A)
  have hη : 0 < η := by positivity
  have hηA : A*η = ε/4 := by
    unfold η
    field_simp [hA.ne']
  have hpLim : Tendsto (fun X : ℕ => (K*(P₀:ℝ)/Real.log (X:ℝ))^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop ht :
      Tendsto (fun X : ℕ => K*(P₀:ℝ)/Real.log (X:ℝ)) atTop (𝓝 0)).pow 2
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop (P₀^2),
    ht.eventually (eventually_ge_atTop (10*(Real.log (P₀:ℝ)+2*halaszMertensConstant))),
    counting_errors hη, hpLim.eventually (eventually_le_nhds (show 0 < ε/2 by positivity))]
    with X hX hXP hlog hc hpe
  intro a ha
  have hP2 : 2 ≤ P₀ := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hsq : (P₀:ℝ) ≤ Real.sqrt (X:ℝ) := by
    have hh : (P₀:ℝ)^2 ≤ X := by exact_mod_cast hXP
    by_contra! h
    have he := pow_lt_pow_left₀ h (Real.sqrt_nonneg (X:ℝ)) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hx.le] at he
    linarith only [he,hh]
  have hkernel := large_kernel hX hP2 hu hlog hsq a
  have hremove := removed_kernel (P₀ := P₀) hX hK a ha
  have hproj := projection_comparison (P₀ := P₀) hX hK a ha
  have hmodel := second_model hK a ha
  have hd := diagonal_bound (X := X) hP₀ a
  have hv := sum_filter_add_sum_filter_not (Nat.primesLE X) (fun p => P₀ < p)
    (fun p => (a p)^2/(p:ℝ))
  change primeVarianceOn (largeBase X P₀) a + primeVarianceOn (smallBase X P₀) a =
    primeVariance X a at hv
  have hv0 := primeVarianceOn_nonneg (smallBase X P₀) a
  have hcount := mul_le_mul_of_nonneg_left hc.1
    (show 0 ≤ 2*K^2*(P₀:ℝ)^2 by positivity)
  have hround := mul_le_mul_of_nonneg_left hc.2 (sq_nonneg K)
  have hround' := (div_le_iff₀ hx).mp (show
      (K^2*(((Nat.primesLE X).card:ℝ)*(1+2*reciprocalMass X)+closePairs X))/(X:ℝ) ≤ K^2*η from by
    rw [mul_div_assoc]
    exact hround)
  have hsumErr : K^2*η + 2*K^2*(P₀:ℝ)^2*η ≤ ε/4 := by
    rw [← hηA]
    dsimp [A]
    linarith only [hη]
  have hbase :
      (1/25:ℝ)*primeVariance X a - (logProj X a)^2 - ε + K^2*η ≤
        diagonal X a - bilinear (Nat.primesLE X) (fun p => 1/(p:ℝ)) (productTail X) a := by
    nlinarith only [hkernel,hremove,hproj,hd,hv,hv0,hcount,hsumErr,hpe,
      sq_nonneg (logProj X a), hε]
  conv_rhs => rw [one_div_mul_eq_div]
  rw [le_div_iff₀ hx]
  have h := mul_le_mul_of_nonneg_right hbase hx.le
  nlinarith only [h,hmodel,hround']

end RuzsaLowerBound

/-! The descent hypothesis and finite interval estimates. -/

private def CoprimeAdditive (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b

private def descents (f : ℕ → ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ f (n + 1) < f n}

private theorem additive_one {f : ℕ → ℝ} (hf : CoprimeAdditive f) : f 1 = 0 := by
  have h := hf 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul] at h
  linarith

private theorem additive_sub_log {f : ℕ → ℝ} (hf : CoprimeAdditive f) (c : ℝ) :
    CoprimeAdditive (fun n => f n - c * Real.log (n : ℝ)) := by
  intro a b ha hb hab
  dsimp only
  rw [hf a b ha hb hab, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

private theorem additive_prime_factors {f : ℕ → ℝ} (hf : CoprimeAdditive f)
    {n : ℕ} (hn : 0 < n) :
    f n = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  have aux (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
      f (∏ p ∈ S, p ^ n.factorization p) = ∑ p ∈ S, f (p ^ n.factorization p) := by
    induction S using Finset.induction_on with
    | empty => simp [additive_one hf]
    | @insert p S hp ih =>
      have hprime := hS p (mem_insert_self p S)
      have hrest q (hq : q ∈ S) := hS q (mem_insert_of_mem hq)
      have hcop : (p ^ n.factorization p).Coprime (∏ q ∈ S, q ^ n.factorization q) :=
        Nat.Coprime.prod_right fun q hq =>
          (((Nat.coprime_primes hprime (hrest q hq)).2 (fun he => hp (he ▸ hq))).pow_left _).pow_right _
      rw [prod_insert hp, sum_insert hp, hf _ _ (pow_pos hprime.pos _)
        (prod_pos fun q hq => pow_pos (hrest q hq).pos _) hcop, ih hrest]
  calc
    f n = f (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
      congrArg f (Nat.prod_primeFactors_pow_factorization hn.ne')
    _ = _ := aux n.primeFactors fun p hp => (Nat.mem_primeFactors.mp hp).1

private noncomputable def intervalMean (X : ℕ) (w : ℕ → ℝ) : ℝ :=
  (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, w n

private theorem intervalMean_nonneg {X : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ Icc 1 X, 0 ≤ w n) : 0 ≤ intervalMean X w :=
  mul_nonneg (by positivity) (sum_nonneg hw)

private theorem intervalMean_mono {X : ℕ} {v w : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 X, v n ≤ w n) :
    intervalMean X v ≤ intervalMean X w :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

private theorem intervalMean_add (X : ℕ) (v w : ℕ → ℝ) :
    intervalMean X (fun n => v n + w n) = intervalMean X v + intervalMean X w := by
  simp only [intervalMean, sum_add_distrib, mul_add]

private theorem intervalMean_mul (X : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    intervalMean X (fun n => c * v n) = c * intervalMean X v := by
  rw [intervalMean, ← mul_sum, intervalMean]
  ring

private theorem descent_count {f : ℕ → ℝ} (h : HasDensity (descents f) 0) :
    Tendsto (fun X : ℕ => (((Icc 1 X).filter (· ∈ descents f)).card : ℝ) / X)
      atTop (𝓝 0) := by
  have hr (X : ℕ) : (range (X + 1)).filter (· ∈ descents f) =
      (Icc 1 X).filter (· ∈ descents f) := by
    apply Finset.ext
    intro n
    rw [Finset.mem_filter, Finset.mem_filter, mem_range, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨⟨h₂.1, by omega⟩, h₂⟩
    · exact ⟨by omega, h₂⟩
  have hh := h.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, hr] at hh
  have hratio : Tendsto (fun X : ℕ => ((X : ℝ) + 1) / X) atTop (𝓝 1) := by
    have hi : Tendsto (fun X : ℕ => (1 : ℝ) / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun X : ℕ => 1 + 1 / (X : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hi
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    field_simp
  have hm := hh.mul hratio
  simp only [zero_mul] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  push_cast
  field_simp

private def clamp (L u : ℝ) : ℝ := max (-L) (min L u)

private theorem clamp_abs {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : |clamp L u| ≤ L := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clamp_of_abs_le {L u : ℝ} (hu : |u| ≤ L) : clamp L u = u := by
  obtain ⟨hl, hu⟩ := abs_le.mp hu
  simp [clamp, min_eq_right hu, max_eq_right hl]

private theorem clamp_increment {L x y : ℝ} (hxy : x ≤ y) :
    0 ≤ clamp L y - clamp L x ∧ clamp L y - clamp L x ≤ y - x := by
  unfold clamp
  constructor
  · exact sub_nonneg.mpr (max_le_max_left _ (min_le_min_left _ hxy))
  · simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem clamp_lipschitz (L x y : ℝ) :
    |clamp L x - clamp L y| ≤ |x - y| := by
  rcases le_total y x with h | h
  · have hh := clamp_increment (L := L) h
    simpa only [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)] using hh.2
  · rw [abs_sub_comm (clamp L x), abs_sub_comm x]
    have hh := clamp_increment (L := L) h
    simpa only [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)] using hh.2

private theorem clamp_cut_error {L : ℝ} (hL : 0 < L) (u : ℝ) :
    (clamp L u - u)^2 ≤ u^4 / L^2 := by
  by_cases hu : |u| ≤ L
  · rw [clamp_of_abs_le hu, sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hs : |clamp L u - u| ≤ |u| := by
      rcases le_total 0 u with hn | hn
      · have hi := clamp_increment (L := L) hn
        rw [clamp_of_abs_le (by simpa using hL.le : |(0 : ℝ)| ≤ L)] at hi
        rw [abs_of_nonpos (by linarith), abs_of_nonneg hn]
        linarith
      · have hi := clamp_increment (L := L) hn
        rw [clamp_of_abs_le (by simpa using hL.le : |(0 : ℝ)| ≤ L)] at hi
        rw [abs_of_nonneg (by linarith), abs_of_nonpos hn]
        linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hLt := pow_le_pow_left₀ hL.le (le_of_not_ge hu) 2
    rw [sq_abs, sq_abs] at hsq
    rw [sq_abs] at hLt
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    calc
      _ ≤ u^2 * L^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg L)
      _ ≤ u^4 := by nlinarith only [mul_le_mul_of_nonneg_left hLt (sq_nonneg u)]

/-! Finite least squares with a capped cost. -/

private noncomputable def residual (f : ℕ → ℝ) (c : ℝ) (p : ℕ) : ℝ :=
  f p - c * Real.log (p : ℝ)

private noncomputable def cappedCost (f : ℕ → ℝ) (X : ℕ) (s c : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE X, min ((s * residual f c p)^2) 1 / (p : ℝ)

private theorem cappedCost_mono (f : ℕ → ℝ) (s c : ℝ) {X Y : ℕ} (h : X ≤ Y) :
    cappedCost f X s c ≤ cappedCost f Y s c := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans h, hprime⟩
  · intro p hp _
    exact div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)

private theorem cappedCost_continuous (f : ℕ → ℝ) (X : ℕ) (s : ℝ) :
    Continuous (cappedCost f X s) := by
  unfold cappedCost residual
  exact continuous_finsetSum _ fun p _ =>
    (((continuous_const.sub (continuous_id.mul continuous_const)).const_mul s).pow 2 |>.min
      continuous_const).div_const _

private theorem cappedCost_eventual_gt {f : ℕ → ℝ}
    (h : ¬ ∃ c M : ℝ, ∀ X, cappedCost f X 1 c ≤ M)
    {s μ : ℝ} (hs : 0 < s) (hμ : μ < 1 / 2) :
    ∀ᶠ X : ℕ in atTop, ∀ c, μ < cappedCost f X s c := by
  by_contra hn
  have hex (Y : ℕ) : ∃ X ≥ Y, ∃ c, cappedCost f X s c ≤ μ := by
    simp only [Filter.eventually_atTop, not_exists, not_forall, not_lt] at hn
    obtain ⟨X, hX, c, hc⟩ := hn Y
    exact ⟨X, hX, c, hc⟩
  let K := (|f 2| + 1 / s) / Real.log 2
  have hK {X : ℕ} {c : ℝ} (hX : 2 ≤ X) (hc : cappedCost f X s c ≤ μ) : c ∈ Set.Icc (-K) K := by
    have hp : 2 ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨hX, Nat.prime_two⟩
    have htwo : min ((s * residual f c 2)^2) 1 / 2 ≤ cappedCost f X s c := by
      simpa only [cappedCost, Nat.cast_ofNat] using single_le_sum
        (f := fun p : ℕ => min ((s * residual f c p)^2) 1 / (p : ℝ))
        (fun p _ => div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg p)) hp
    have hu : (s * residual f c 2)^2 < 1 := by
      by_contra! he
      rw [min_eq_right he] at htwo
      linarith
    have habs : |s * residual f c 2| ≤ 1 := by
      by_contra! he
      have hsquare := pow_lt_pow_left₀ he zero_le_one (by decide : 2 ≠ 0)
      rw [sq_abs] at hsquare
      linarith
    have hr : |residual f c 2| ≤ 1 / s := by
      rw [abs_mul, abs_of_pos hs] at habs
      exact (le_div_iff₀ hs).2 (by linarith)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc' : |c| ≤ K := by
      apply (le_div_iff₀ hl).2
      rw [← abs_of_pos hl, ← abs_mul, ← show f 2 - residual f c 2 = c * Real.log 2 by
        simp [residual]]
      exact (abs_sub _ _).trans (add_le_add_right hr _)
    exact abs_le.mp hc'
  let A (X : ℕ) : Set ℝ := {c | cappedCost f X s c ≤ μ}
  have hclosed (X : ℕ) : IsClosed (A X) :=
    isClosed_le (cappedCost_continuous f X s) continuous_const
  have hfinite (S : Finset ℕ) : (Set.Icc (-K) K ∩ ⋂ X ∈ S, A X).Nonempty := by
    obtain ⟨X, hX, c, hc⟩ := hex (max 2 (S.sup id))
    refine ⟨c, hK ((le_max_left _ _).trans hX) hc, Set.mem_iInter₂.mpr ?_⟩
    intro Y hY
    exact (cappedCost_mono f s c ((le_sup (f := id) hY).trans
      ((le_max_right _ _).trans hX))).trans hc
  obtain ⟨c, _, hc⟩ := isCompact_Icc.inter_iInter_nonempty A hclosed hfinite
  refine h ⟨c, max ((s⁻¹)^2) 1 * μ, fun X => ?_⟩
  have hscale : ∀ u : ℝ, min (u^2) 1 ≤ max ((s⁻¹)^2) 1 * min ((s * u)^2) 1 := by
    intro u
    rcases le_total ((s*u)^2) 1 with ht | ht
    · rw [min_eq_left ht]
      calc
        _ ≤ u^2 := min_le_left _ _
        _ = (s⁻¹)^2 * (s*u)^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · rw [min_eq_right ht, mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  have hbound := Set.mem_iInter.mp hc X
  calc
    _ ≤ max ((s⁻¹)^2) 1 * cappedCost f X s c := by
      unfold cappedCost
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc, one_mul]
      exact div_le_div_of_nonneg_right (hscale _) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound ((zero_le_one' ℝ).trans (le_max_right _ _))

private noncomputable def fitSlope (f : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ p ∈ S, f p * Real.log (p : ℝ) / (p : ℝ)) /
    (∑ p ∈ S, (Real.log (p : ℝ))^2 / (p : ℝ))

private theorem fitSlope_projection (f : ℕ → ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, residual f (fitSlope f S) p * Real.log (p : ℝ) / (p : ℝ)) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hden : 0 < ∑ p ∈ S, (Real.log (p : ℝ))^2 / (p : ℝ) := by
    obtain ⟨p, hp⟩ := hne
    have hlog := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast (hS p hp).one_lt)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
    have hterm : 0 < (Real.log (p : ℝ))^2 / (p : ℝ) :=
      div_pos (sq_pos_of_pos hlog) hp0
    exact hterm.trans_le (single_le_sum (f := fun q : ℕ => (Real.log (q : ℝ))^2 / (q : ℝ))
      (fun q _ => by positivity) hp)
  have he (p : ℕ) :
      residual f (fitSlope f S) p * Real.log (p : ℝ) / (p : ℝ) =
        f p * Real.log (p : ℝ) / (p : ℝ) -
          fitSlope f S * ((Real.log (p : ℝ))^2 / (p : ℝ)) := by
    unfold residual
    ring
  simp_rw [he, sum_sub_distrib, ← mul_sum]
  simp [fitSlope, hden.ne']

private theorem fitSlope_min (f : ℕ → ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (c : ℝ) :
    primeVarianceOn S (residual f (fitSlope f S)) ≤ primeVarianceOn S (residual f c) := by
  let c₀ := fitSlope f S
  have he (p : ℕ) : (residual f c p)^2 / (p : ℝ) =
      (residual f c₀ p)^2 / (p : ℝ) +
      (2 * (c₀ - c)) * (residual f c₀ p * Real.log (p : ℝ) / (p : ℝ)) +
      (c₀ - c)^2 * ((Real.log (p : ℝ))^2 / (p : ℝ)) := by
    unfold residual
    ring
  unfold primeVarianceOn
  simp_rw [he, sum_add_distrib, ← mul_sum]
  rw [show (∑ p ∈ S, residual f c₀ p * Real.log (p : ℝ) / (p : ℝ)) = 0 from
    fitSlope_projection f hS]
  have hh : 0 ≤ (c₀-c)^2 * ∑ p ∈ S, (Real.log (p : ℝ))^2 / (p : ℝ) :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity)
  linarith

private noncomputable def primeMass (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, 1 / (p : ℝ)

private theorem primeMass_nonneg (S : Finset ℕ) : 0 ≤ primeMass S :=
  sum_nonneg (fun _ _ => by positivity)

private noncomputable def fitCost (f : ℕ → ℝ) (P S : Finset ℕ) (s : ℝ) : ℝ :=
  s^2 * primeVarianceOn S (residual f (fitSlope f S)) + primeMass (P \ S)

private theorem scaled_variance (S : Finset ℕ) (u : ℕ → ℝ) (s : ℝ) :
    primeVarianceOn S (fun p => s * u p) = s^2 * primeVarianceOn S u := by
  simp only [primeVarianceOn, mul_pow, mul_div_assoc, mul_sum]

private theorem cappedCost_split (f : ℕ → ℝ) (X : ℕ) (s c : ℝ)
    {S : Finset ℕ} (hS : S ⊆ Nat.primesLE X) :
    cappedCost f X s c ≤ s^2 * primeVarianceOn S (residual f c) +
      primeMass (Nat.primesLE X \ S) := by
  unfold cappedCost
  rw [← sum_sdiff hS, ← scaled_variance, add_comm]
  apply add_le_add <;> apply sum_le_sum <;> intro p hp
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)

set_option maxHeartbeats 1000000 in
private theorem exists_capped_fit {f : ℕ → ℝ} {X : ℕ} {b μ : ℝ}
    (hμ : 0 < μ) (h : ∀ c, μ < cappedCost f X b c) (hb : 0 < b) :
    ∃ s ∈ Set.Ioo 0 b, ∃ S ⊆ Nat.primesLE X, ∃ c : ℝ,
      cappedCost f X s c = μ ∧
      (∀ p ∈ Nat.primesLE X, |s * residual f c p| < 1 → p ∈ S) ∧
      (∀ p ∈ S, |s * residual f c p| ≤ 1) ∧
      (∑ p ∈ S, residual f c p * Real.log (p : ℝ) / (p : ℝ)) = 0 := by
  let P := Nat.primesLE X
  let hne : P.powerset.Nonempty := ⟨P, mem_powerset.mpr Subset.rfl⟩
  let C (s : ℝ) := P.powerset.inf' hne (fun S => fitCost f P S s)
  have hC : Continuous C := by
    unfold C
    apply Continuous.finset_inf'_apply hne
    intro S hS
    unfold fitCost
    fun_prop
  have hmin (s : ℝ) : ∃ S ⊆ P, C s = fitCost f P S s := by
    obtain ⟨S, hS, he⟩ := exists_mem_eq_inf' hne (fun S => fitCost f P S s)
    exact ⟨S, mem_powerset.mp hS, he⟩
  have hlower (s c : ℝ) : C s ≤ cappedCost f X s c := by
    let S := P.filter (fun p => (s * residual f c p)^2 ≤ 1)
    have hle : C s ≤ fitCost f P S s := inf'_le _ (mem_powerset.mpr (filter_subset _ _))
    have hcost : cappedCost f X s c =
        s^2 * primeVarianceOn S (residual f c) + primeMass (P \ S) := by
      unfold cappedCost
      rw [← sum_sdiff (show S ⊆ P from filter_subset _ _), ← scaled_variance, add_comm]
      congr 1
      · apply sum_congr rfl
        intro p hp
        rw [min_eq_left (mem_filter.mp hp).2]
      · apply sum_congr rfl
        intro p hp
        rw [min_eq_right]
        have ht := mem_sdiff.mp hp
        exact le_of_lt (lt_of_not_ge fun hp' => ht.2 (mem_filter.mpr ⟨ht.1, hp'⟩))
    rw [hcost]
    have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact hle.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (fitSlope_min f hS c) (sq_nonneg s)) _)
  have hzero : C 0 ≤ 0 := by
    have he : C 0 ≤ fitCost f P P 0 := inf'_le _ (mem_powerset.mpr Subset.rfl)
    simpa [fitCost, primeMass] using he
  have hbig : μ < C b := by
    obtain ⟨S, hS, he⟩ := hmin b
    exact (h (fitSlope f S)).trans_le (he ▸ cappedCost_split f X b (fitSlope f S) hS)
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc hb.le hC.continuousOn
    (show μ ∈ Set.Icc (C 0) (C b) from ⟨hzero.trans hμ.le, hbig.le⟩)
  have hsb : s ∈ Set.Ioo 0 b := by
    constructor
    · apply lt_of_le_of_ne hs.1
      intro he
      rw [← he] at hsc
      linarith
    · apply lt_of_le_of_ne hs.2
      intro he
      rw [he] at hsc
      linarith
  obtain ⟨S, hS, hfit⟩ := hmin s
  let c := fitSlope f S
  have hcost := cappedCost_split f X s c hS
  rw [show s^2 * primeVarianceOn S (residual f c) + primeMass (P \ S) =
    C s from hfit.symm] at hcost
  have hcosteq := le_antisymm hcost (hlower s c)
  have hterm (p : ℕ) :
      min ((s * residual f c p)^2) 1 / (p : ℝ) ≤
        (if p ∈ S then (s * residual f c p)^2 else 1) / (p : ℝ) := by
    split_ifs
    · exact div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have hsum :
      (∑ p ∈ P, (if p ∈ S then (s * residual f c p)^2 else 1) / (p : ℝ)) = C s := by
    rw [hfit, fitCost, ← scaled_variance, ← sum_sdiff hS, add_comm]
    congr 1
    · exact sum_congr rfl fun p hp => by rw [ite_eq_left hp]
    · exact sum_congr rfl fun p hp => by rw [ite_eq_right (mem_sdiff.mp hp).2]
  have heq p (hp : p ∈ P) :
      min ((s * residual f c p)^2) 1 = (if p ∈ S then (s * residual f c p)^2 else 1) := by
    have hdiv := (sum_eq_sum_iff_of_le (fun p _ => hterm p)).mp
      (hcosteq.trans hsum.symm) p hp
    exact (div_left_inj₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero)).mp hdiv
  refine ⟨s, hsb, S, hS, c, hcosteq.trans hsc, ?_, ?_, fitSlope_projection f
    (fun p hp => (Nat.mem_primesLE.mp (hS hp)).2)⟩
  · intro p hp hu
    by_contra hnot
    have he := heq p hp
    rw [ite_eq_right hnot, min_eq_left (by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu.le 2)] at he
    have hh := pow_lt_pow_left₀ hu (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs, one_pow] at hh
    linarith
  · intro p hp
    have he := heq p (hS hp)
    rw [ite_eq_left hp] at he
    have hh := (min_le_right ((s * residual f c p)^2) 1)
    rw [he] at hh
    exact abs_le_of_sq_le_sq (by simpa using hh) zero_le_one

/-! Uniform control of bounded transforms on short intervals. -/

private theorem sum_shift_le (S T : Finset ℕ) (j : ℕ) (w : ℕ → ℝ)
    (hm : ∀ n ∈ S, n + j ∈ T) (hw : ∀ n ∈ T, 0 ≤ w n) :
    (∑ n ∈ S, w (n + j)) ≤ ∑ n ∈ T, w n := by
  apply sum_le_sum_of_injOn (· + j) (fun a _ b _ h => Nat.add_right_cancel h)
  · intro n hn
    obtain ⟨m, hm', rfl⟩ := mem_image.mp hn
    exact hm m hm'
  · intro n hn
    exact le_rfl
  · intro n hn _
    exact hw n hn

private theorem sum_delta (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    (∑ n ∈ Icc a b, (w (n + 1) - w n)) = w (b + 1) - w a := by
  rw [show Icc a b = Ico a (b + 1) from by
    ext n; simp only [mem_Icc, mem_Ico]; omega]
  exact sum_Ico_sub w hab

private theorem clamp_variation (f : ℕ → ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (d m : ℝ) (X : ℕ) :
    let F n := clamp L (s * f n - d * Real.log (n : ℝ) - m)
    (∑ n ∈ Icc 1 X, |F (n + 1) - F n|) ≤
      2 * L + 4 * L * (((Icc 1 X).filter (· ∈ descents f)).card : ℝ) +
        2 * |d| * Real.log ((X + 1 : ℕ) : ℝ) := by
  dsimp only
  let u n := s * f n - d * Real.log (n : ℝ) - m
  let F n := clamp L (u n)
  let l (n : ℕ) := Real.log (n : ℝ)
  change (∑ n ∈ Icc 1 X, |F (n + 1) - F n|) ≤ _
  have ht n (hn : n ∈ Icc 1 X) : 0 ≤ l (n + 1) - l n := by
    have hpos : 0 < n := (mem_Icc.mp hn).1
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.le_succ n))
  have hdrop n (hn : n ∈ Icc 1 X) : F n - F (n + 1) ≤
      (if n ∈ descents f then 2*L else 0) + |d| * (l (n + 1) - l n) := by
    by_cases ha : n ∈ descents f
    · rw [ite_eq_left ha]
      have h₁ := (abs_le.mp (clamp_abs hL (u n))).2
      have h₂ := (abs_le.mp (clamp_abs hL (u (n + 1)))).1
      have h₃ := mul_nonneg (abs_nonneg d) (ht n hn)
      dsimp only [F]
      linarith
    · rw [ite_eq_right ha, zero_add]
      by_cases hu : u n ≤ u (n + 1)
      · have h₁ := (clamp_increment (L := L) hu).1
        have h₂ := mul_nonneg (abs_nonneg d) (ht n hn)
        dsimp only [F]
        linarith
      · have h₁ := (clamp_increment (L := L) (le_of_not_ge hu)).2
        have hf : f n ≤ f (n + 1) := le_of_not_gt fun h => ha ⟨(mem_Icc.mp hn).1, h⟩
        have h₂ := mul_le_mul_of_nonneg_left hf hs
        have h₃ := mul_le_mul_of_nonneg_right (le_abs_self d) (ht n hn)
        dsimp only [F, u, l] at *
        nlinarith only [h₁, h₂, h₃]
  have hp n (hn : n ∈ Icc 1 X) : |F (n+1) - F n| ≤
      (F (n+1) - F n) + 2 * ((if n ∈ descents f then 2*L else 0) +
        |d| * (l (n+1) - l n)) := by
    have hb : 0 ≤ (if n ∈ descents f then 2*L else 0) + |d| * (l (n+1) - l n) :=
      (add_nonneg (by split_ifs <;> positivity) (mul_nonneg (abs_nonneg d) (ht n hn)))
    rw [abs_le]
    constructor <;> linarith only [hdrop n hn, hb]
  have he := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_delta F 1 X (by omega),
    sum_delta l 1 X (by omega), ← sum_filter] at he
  simp only [sum_const, nsmul_eq_mul, l, Nat.cast_one, Real.log_one, sub_zero] at he
  have h₁ := (abs_le.mp (clamp_abs hL (u (X + 1)))).2
  have h₂ := (abs_le.mp (clamp_abs hL (u 1))).1
  dsimp only [F] at he
  nlinarith only [he, h₁, h₂]

private theorem clamp_variation_eventually {f : ℕ → ℝ} (hf : HasDensity (descents f) 0)
    {L D η : ℝ} (hL : 0 ≤ L) (_hD : 0 ≤ D) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ s d m : ℝ, 0 ≤ s → |d| ≤ D →
      let F n := clamp L (s * f n - d * Real.log (n : ℝ) - m)
      intervalMean X (fun n => |F (n + 1) - F n|) < η := by
  have hX : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun X : ℕ => Real.log ((X : ℝ) + 1) / X) atTop (𝓝 0) := by
    have hshift : Tendsto (fun X : ℕ => (X : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1 hX
    have hratio : Tendsto (fun X : ℕ => 1 + 1 / (X : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have hh : Tendsto (fun X : ℕ => (1 : ℝ) / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hX
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hh
    have hlog0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hh := (hlog0.comp hshift).mul hratio
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX'
    have hx : (0 : ℝ) < X := by exact_mod_cast hX'
    have hx' : (X : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp
  have hz : Tendsto (fun X : ℕ =>
      (2 * L) / (X : ℝ) + 4 * L * ((((Icc 1 X).filter (· ∈ descents f)).card : ℝ) / X) +
        2 * D * (Real.log ((X : ℝ) + 1) / X)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun X : ℕ => (2 * L) / (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hX
    simpa only [mul_zero, add_zero] using
      (h₁.add ((descent_count hf).const_mul (4*L))).add (hlog.const_mul (2*D))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hz.eventually (eventually_lt_nhds hη)]
    with X h1 hsmall
  intro s d m hs hd
  dsimp only
  refine lt_of_le_of_lt ?_ hsmall
  unfold intervalMean
  rw [one_div_mul_eq_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  have hv := clamp_variation f hL hs d m X
  push_cast at hv
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two)
    (Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) X]))
  push_cast
  linarith only [hv, hh]

private theorem shortAverage_sub_const {H : ℕ} (hH : 0 < H) (z : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    shortAverage H (fun j => z j - c) n = shortAverage H z n - c := by
  have hH' : (H : ℝ) ≠ 0 := by positivity
  simp only [shortAverage, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp

private theorem shortAverage_square {H : ℕ} (hH : 0 < H) (z : ℕ → ℝ) (n : ℕ) :
    (shortAverage H z n)^2 ≤ shortAverage H (fun m => (z m)^2) n := by
  have hs := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun h => z (n + (h + 1)))
  rw [card_range] at hs
  have hH' : 0 < (H : ℝ) := by positivity
  unfold shortAverage
  rw [mul_pow, one_div_pow, one_div_mul_eq_div, one_div_mul_eq_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hH') hH').mpr
  calc
    _ ≤ ((H : ℝ) * ∑ h ∈ range H, z (n + (h + 1)) ^ 2) * H :=
      mul_le_mul_of_nonneg_right hs hH'.le
    _ = _ := by ring

private theorem sum_shortAverage_le {X H : ℕ} (hH : 0 < H)
    (S : Finset ℕ) (hw : ∀ n ∈ Icc 1 X, 0 ≤ w n)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n + H ≤ X) :
    (∑ n ∈ S, shortAverage H w n) ≤ ∑ n ∈ Icc 1 X, w n := by
  simp only [shortAverage, ← mul_sum]
  rw [sum_comm]
  have hu : (∑ i ∈ range H, ∑ n ∈ S, w (n + (i + 1))) ≤
      ∑ _i ∈ range H, ∑ n ∈ Icc 1 X, w n := by
    apply sum_le_sum
    intro i hi
    apply sum_shift_le _ _ _ _ _ hw
    intro n hn
    have h := hS n hn
    have h' := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / (H : ℝ))).trans_eq ?_
  simp [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (show (H : ℝ) ≠ 0 by positivity)]

private theorem abs_shift_le {F : ℕ → ℝ} (n j : ℕ) :
    |F (n + j) - F n| ≤ ∑ i ∈ range j, |F (n + i + 1) - F (n + i)| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have h := abs_add_le (F (n + j + 1) - F (n + j)) (F (n + j) - F n)
    rw [show F (n + j + 1) - F (n + j) + (F (n + j) - F n) =
      F (n + j + 1) - F n by ring] at h
    exact h.trans (by linarith)

private theorem shift_variation_sq {X H : ℕ} (hH : 0 < H) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n + H ≤ X) {F : ℕ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ n j : ℕ, |F (n + j) - F n| ≤ 2*L) :
    (∑ n ∈ S, (F n - shortAverage H F n)^2) ≤
      (2 * L * H) * ∑ n ∈ Icc 1 X, |F (n + 1) - F n| := by
  let w n := |F (n + 1) - F n|
  have hx : 0 < (H : ℝ) := by positivity
  have hshift (j : ℕ) (hj : j ≤ H) :
      (∑ n ∈ S, (F (n + j) - F n)^2) ≤ 2*L * ((H : ℝ) * ∑ n ∈ Icc 1 X, w n) := by
    have he n : (F (n + j) - F n)^2 ≤ 2 * L * ∑ i ∈ range j, w (n + i) := by
      calc
        _ = |F (n + j) - F n| * |F (n + j) - F n| := by rw [← sq, sq_abs]
        _ ≤ (2*L) * |F (n + j) - F n| := mul_le_mul_of_nonneg_right (hF n j) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_shift_le n j) (by positivity)
    refine (sum_le_sum fun n _ => he n).trans ?_
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ _i ∈ range j, ∑ n ∈ Icc 1 X, w n := by
        apply sum_le_sum
        intro i hi
        apply sum_shift_le S (Icc 1 X) i w _ (fun _ _ => abs_nonneg _)
        intro n hn
        have h := hS n hn
        have hi' := mem_range.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sum_nonneg fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ n ∈ S, shortAverage H (fun m => (F m - F n)^2) n := by
      apply sum_le_sum
      intro n hn
      have hh := shortAverage_square hH (fun m => F m - F n) n
      rw [shortAverage_sub_const hH] at hh
      rwa [show (F n - shortAverage H F n)^2 = (shortAverage H F n - F n)^2 by ring]
    _ = (1/(H:ℝ)) * ∑ j ∈ range H, ∑ n ∈ S, (F (n + (j + 1)) - F n)^2 := by
      simp only [shortAverage, ← mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      have he := sum_le_sum (s := range H) fun j hj => hshift (j + 1) (mem_range.mp hj)
      refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (H : ℝ))).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
      ring

private theorem short_comparison {X H : ℕ} (hH : 0 < H) (S : Finset ℕ)
    (hS : ∀ n ∈ S, H ≤ n ∧ n + H ≤ X) {F z : ℕ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ n j : ℕ, |F (n + j) - F n| ≤ 2*L) (m : ℝ) :
    (1/(X:ℝ)) * (∑ n ∈ S, (z n - m)^2) ≤
      8 * intervalMean X (fun n => (F n - (z n - m))^2) +
      8 * L * H * intervalMean X (fun n => |F (n + 1) - F n|) +
      4 * ((1/(X:ℝ)) * ∑ n ∈ Icc H X, (shortAverage H z n - m)^2) := by
  let u n := z n - m
  let e n := F n - u n
  have hpoint n : (u n)^2 ≤ 4 * ((e n)^2 + (F n - shortAverage H F n)^2 +
      (shortAverage H e n)^2 + (shortAverage H u n)^2) := by
    have heq : -e n + (F n - shortAverage H F n) +
        shortAverage H e n + shortAverage H u n = u n := by
      have hh := shortAverage_add H e u n
      change shortAverage H (fun m => e m + u m) n = _ at hh
      have hfun : (fun m => e m + u m) = F := by
        funext i
        dsimp only [e]
        ring
      rw [hfun] at hh
      dsimp only [e]
      linarith only [hh]
    rw [← heq]
    nlinarith only [sq_nonneg (-e n - (F n - shortAverage H F n)),
      sq_nonneg (-e n - shortAverage H e n), sq_nonneg (-e n - shortAverage H u n),
      sq_nonneg (F n - shortAverage H F n - shortAverage H e n),
      sq_nonneg (F n - shortAverage H F n - shortAverage H u n),
      sq_nonneg (shortAverage H e n - shortAverage H u n)]
  have hS' n (hn : n ∈ S) : 1 ≤ n ∧ n + H ≤ X :=
    ⟨hH.trans_le (hS n hn).1, (hS n hn).2⟩
  have he : (∑ n ∈ S, (e n)^2) ≤ ∑ n ∈ Icc 1 X, (e n)^2 :=
    sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Icc.mpr
      ⟨(hS' n hn).1, (Nat.le_add_right n H).trans (hS' n hn).2⟩)
      (fun _ _ _ => sq_nonneg _)
  have hE : (∑ n ∈ S, (shortAverage H e n)^2) ≤ ∑ n ∈ Icc 1 X, (e n)^2 :=
    (sum_le_sum fun n _ => shortAverage_square hH e n).trans
      (sum_shortAverage_le hH S (fun _ _ => sq_nonneg _) hS')
  have hU : (∑ n ∈ S, (shortAverage H u n)^2) ≤
      ∑ n ∈ Icc H X, (shortAverage H z n - m)^2 := by
    simp only [u, shortAverage_sub_const hH]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Icc.mpr
      ⟨(hS n hn).1, (Nat.le_add_right n H).trans (hS n hn).2⟩)
      (fun _ _ _ => sq_nonneg _)
  have hv := shift_variation_sq hH S hS' hL hF
  have ht := sum_le_sum (s := S) (fun n _ => hpoint n)
  simp only [← mul_sum, sum_add_distrib] at ht
  have hraw : (∑ n ∈ S, (u n)^2) ≤
      8 * (∑ n ∈ Icc 1 X, (e n)^2) +
      8 * L * H * (∑ n ∈ Icc 1 X, |F (n + 1) - F n|) +
      4 * ∑ n ∈ Icc H X, (shortAverage H z n - m)^2 := by
    linarith only [ht, he, hE, hv, hU]
  have hh := mul_le_mul_of_nonneg_left hraw (show 0 ≤ 1 / (X : ℝ) by positivity)
  unfold intervalMean
  dsimp only [u, e] at hh
  linarith only [hh]

private theorem boundary_fourth {X H : ℕ} (hX : 0 < X) (hH : 0 < H) (u : ℕ → ℝ) :
    let B := Icc 1 X \ Icc H (X - H)
    ((1/(X:ℝ)) * ∑ n ∈ B, (u n)^2)^2 ≤
      ((2 * H : ℝ) / X) * intervalMean X (fun n => (u n)^4) := by
  dsimp only
  let B := Icc 1 X \ Icc H (X-H)
  have hsub : B ⊆ Icc 1 (H-1) ∪ Icc (X-H+1) X := by
    intro n hn
    change n ∈ Icc 1 X \ Icc H (X-H) at hn
    rw [mem_union, mem_Icc, mem_Icc]
    have hh := mem_sdiff.mp hn
    rw [mem_Icc] at hh
    have ht : ¬ (H ≤ n ∧ n ≤ X-H) := fun h => hh.2 (mem_Icc.mpr h)
    omega
  have hcard : B.card ≤ 2 * H := by
    calc
      _ ≤ (Icc 1 (H-1) ∪ Icc (X-H+1) X).card := card_le_card hsub
      _ ≤ (Icc 1 (H-1)).card + (Icc (X-H+1) X).card := card_union_le _ _
      _ ≤ _ := by simp only [Nat.card_Icc]; omega
  have he := sq_sum_le_card_mul_sum_sq (s := B) (f := fun n => (u n)^2)
  have hb : (∑ n ∈ B, (u n)^2)^2 ≤ (2 * H : ℝ) * ∑ n ∈ Icc 1 X, (u n)^4 := by
    simp only [← pow_mul] at he
    have hc : (B.card : ℝ) ≤ 2 * H := by exact_mod_cast hcard
    have hs : (∑ n ∈ B, (u n)^4) ≤ ∑ n ∈ Icc 1 X, (u n)^4 :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
    norm_num at he
    exact he.trans (mul_le_mul hc hs (sum_nonneg fun _ _ => by positivity) (by positivity))
  unfold intervalMean
  rw [mul_pow, one_div_pow, one_div_mul_eq_div]
  apply (div_le_iff₀ (show 0 < (X:ℝ)^2 by positivity)).mpr
  refine hb.trans_eq ?_
  field_simp

/-! Counting multiples and truncating prime power contributions. -/

open OAI.TwoPointCorrelations in
private theorem intervalMean_dvd_le (X : ℕ) {d : ℕ} (hd : 0 < d) :
    intervalMean X (fun n => if d ∣ n then 1 else 0) ≤ 1 / (d : ℝ) := by
  unfold intervalMean
  rw [mrt_count_multiples hd X]
  have h := Nat.cast_div_le (α := ℝ) (m := X) (n := d)
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  · calc
      _ ≤ (1/(X:ℝ)) * ((X:ℝ)/d) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp

private theorem intervalMean_any_dvd_le {ι : Type*} (X : ℕ) (S : Finset ι) (d : ι → ℕ)
    (hd : ∀ p ∈ S, 0 < d p) :
    intervalMean X (fun n => if ∃ p ∈ S, d p ∣ n then 1 else 0) ≤
      ∑ p ∈ S, 1 / (d p : ℝ) := by
  calc
    _ ≤ intervalMean X (fun n => ∑ p ∈ S, if d p ∣ n then 1 else 0) := by
      apply intervalMean_mono
      intro n hn
      split_ifs with he
      · obtain ⟨p, hp, hpn⟩ := he
        simpa only [ite_eq_left hpn] using single_le_sum (fun q (_ : q ∈ S) =>
          show (0 : ℝ) ≤ if d q ∣ n then 1 else 0 from by split_ifs <;> norm_num) hp
      · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ p ∈ S, intervalMean X (fun n => if d p ∣ n then 1 else 0) := by
      unfold intervalMean
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun p hp => intervalMean_dvd_le X (hd p hp)

private theorem prime_series_tail {f : ℕ → ℝ} (h : ∃ M, ∀ X, cappedCost f X 1 0 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, P < p ∧ p.Prime) →
      (∑ p ∈ S, (min ((f p)^2) 1 / (p : ℝ) + 1 / (p : ℝ)^2)) < δ := by
  let w (n : ℕ) : ℝ := if n.Prime then min ((f n)^2) 1 / (n : ℝ) else 0
  obtain ⟨M, hM⟩ := h
  have hw : ∀ n, 0 ≤ w n := by
    intro n
    unfold w
    split_ifs
    · exact div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    · rfl
  have hs : Summable w := by
    apply summable_of_sum_le hw (c := M)
    intro S
    have hsub : S ⊆ range (S.sup id + 1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hp))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)).trans ?_
    have hsum : (∑ p ∈ range (S.sup id + 1), w p) = cappedCost f (S.sup id) 1 0 := by
      simp only [w, ← sum_filter, cappedCost, residual, zero_mul, sub_zero, one_mul]
      congr 1
    exact hsum.le.trans (hM _)
  have hs₂ : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨S₀, hS₀⟩ := summable_iff_vanishing_norm.mp (hs.add hs₂) δ hδ
  refine ⟨S₀.sup id, fun S hS => ?_⟩
  have hdis : Disjoint S S₀ := disjoint_left.mpr fun p hp hp₀ =>
    (not_lt_of_ge (le_sup (f := id) hp₀)) (hS p hp).1
  have hb := hS₀ S hdis
  have he : (∑ p ∈ S, (w p + 1 / (p : ℝ)^2)) =
      ∑ p ∈ S, (min ((f p)^2) 1 / (p : ℝ) + 1 / (p : ℝ)^2) :=
    sum_congr rfl fun p hp => by simp [w, (hS p hp).2]
  rw [he, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans_lt hb

private theorem choose_power_cutoff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ E ≥ 2, (∑ p ∈ S, 1 / (p : ℝ)^E) < δ := by
  have ht : Tendsto (fun E : ℕ => ∑ p ∈ S, 1 / (p : ℝ)^E) atTop (𝓝 0) := by
    have hlim p (hp : p ∈ S) :
        Tendsto (fun E : ℕ => 1 / (p : ℝ)^E) atTop (𝓝 0) := by
      have hp' : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ p))
          (inv_lt_one_of_one_lt₀ hp')
    simpa using tendsto_finsetSum S hlim
  exact ((eventually_ge_atTop (2:ℕ)).and
    (ht.eventually (eventually_lt_nhds hδ))).exists

private def cappedValuation (p E n : ℕ) : ℕ :=
  if p^E ∣ n then E else n.factorization p

private theorem cappedValuation_lt {p E n : ℕ} (hp : p.Prime) (hn : ¬ p^E ∣ n) :
    n.factorization p < E := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  exact lt_of_not_ge fun he => hn ((hp.pow_dvd_iff_le_factorization hn0).2 he)

private theorem cappedValuation_eq {p E n m : ℕ} (hp : p.Prime)
    (hd : ∀ k ≤ E, p^k ∣ n ↔ p^k ∣ m) :
    cappedValuation p E n = cappedValuation p E m := by
  have he := hd E le_rfl
  by_cases hn : p^E ∣ n
  · simp [cappedValuation, hn, he.mp hn]
  · have hm : ¬ p^E ∣ m := fun h => hn (he.mpr h)
    have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
    have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
    simp only [cappedValuation, hn, hm, ite_false]
    apply le_antisymm
    · exact (hp.pow_dvd_iff_le_factorization hm0).1 ((hd _
        (cappedValuation_lt hp hn).le).mp ((hp.pow_dvd_iff_le_factorization hn0).2 le_rfl))
    · exact (hp.pow_dvd_iff_le_factorization hn0).1 ((hd _
        (cappedValuation_lt hp hm).le).mpr ((hp.pow_dvd_iff_le_factorization hm0).2 le_rfl))

private theorem cappedValuation_modEq {p E n m N : ℕ} (hp : p.Prime) (hd : p^E ∣ N)
    (h : n ≡ m [MOD N]) : cappedValuation p E n = cappedValuation p E m := by
  apply cappedValuation_eq hp
  intro j hj
  have hh := h.of_dvd ((pow_dvd_pow p hj).trans hd)
  exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)),
    fun h => Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩

private theorem cappedValuation_reflect {p E n N : ℕ} (hp : p.Prime) (hd : p^E ∣ N)
    (hn : n ≤ N) : cappedValuation p E (N - n) = cappedValuation p E n := by
  apply cappedValuation_eq hp
  intro j hj
  have hN := (pow_dvd_pow p hj).trans hd
  constructor
  · intro hh
    have ht := Nat.dvd_sub hN hh
    rwa [show N - (N - n) = n by omega] at ht
  · exact Nat.dvd_sub hN

private noncomputable def cappedPrimePart (f : ℕ → ℝ) (S : Finset ℕ) (E n : ℕ) : ℝ :=
  ∑ p ∈ S, f (p ^ cappedValuation p E n)

private theorem cappedPrimePart_modEq (f : ℕ → ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {E n m Q : ℕ}
    (hQ : ∀ p ∈ S, p^E ∣ Q) (h : n ≡ m [MOD Q]) :
    cappedPrimePart f S E n = cappedPrimePart f S E m :=
  sum_congr rfl fun p hp => by rw [cappedValuation_modEq (hS p hp) (hQ p hp) h]

private theorem cappedPrimePart_reflect (f : ℕ → ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {E n Q : ℕ}
    (hQ : ∀ p ∈ S, p^E ∣ Q) (hn : n ≤ Q) :
    cappedPrimePart f S E (Q - n) = cappedPrimePart f S E n :=
  sum_congr rfl fun p hp => by rw [cappedValuation_reflect (hS p hp) (hQ p hp) hn]

private theorem half_nonincreasing_residues (f : ℕ → ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {E Q : ℕ} (hQ : ∀ p ∈ S, p^E ∣ Q) :
    Q ≤ 2 * ((range Q).filter fun r =>
      cappedPrimePart f S E (r + 1) ≤ cappedPrimePart f S E r).card := by
  let g := cappedPrimePart f S E
  let P (r : ℕ) := g (r + 1) ≤ g r
  have hi : ((range Q).filter fun r => ¬ P r).card ≤ ((range Q).filter P).card := by
    apply card_le_card_of_injOn (fun r => Q - 1 - r)
    · intro r hr
      obtain ⟨hr, hnr⟩ := mem_filter.mp hr
      have hr' := mem_range.mp hr
      have he : Q - 1 - r + 1 = Q - r := by omega
      have hc : Q - 1 - r = Q - (r + 1) := by omega
      change Q - 1 - r ∈ _
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      change cappedPrimePart f S E (Q - 1 - r + 1) ≤ cappedPrimePart f S E (Q - 1 - r)
      rw [he, hc, cappedPrimePart_reflect f hS hQ (by omega : r ≤ Q),
        cappedPrimePart_reflect f hS hQ (by omega : r + 1 ≤ Q)]
      exact (lt_of_not_ge hnr).le
    · intro x hx y hy hxy
      have hx' := mem_range.mp (mem_filter.mp hx).1
      have hy' := mem_range.mp (mem_filter.mp hy).1
      change Q - 1 - x = Q - 1 - y at hxy
      omega
  have hc := card_filter_add_card_filter_not (s := range Q) (p := P)
  rw [card_range] at hc
  change Q ≤ 2 * ((range Q).filter P).card
  omega

private theorem two_residue_count {G : Finset ℕ} {Q R r X : ℕ}
    (hG : G ⊆ range Q) (hQ : 0 < Q) (hR : 0 < R) (hcop : Q.Coprime R)
    (hhalf : Q ≤ 2 * G.card) (hX : 4 * (Q * R) ≤ X) :
    (X : ℝ) / (4 * R) ≤
      (((Icc 1 X).filter fun n => Nat.mod n Q ∈ G ∧ n ≡ r [MOD R]).card : ℝ) := by
  let N := Q * R
  let J := X / N - 1
  let crt (a : ℕ) : ℕ := Nat.chineseRemainder hcop a r
  let F (v : ℕ × ℕ) := v.2 * N + crt v.1
  have hN : 0 < N := Nat.mul_pos hQ hR
  have hcrt a : crt a < N := Nat.chineseRemainder_lt_mul hcop _ _ hQ.ne' hR.ne'
  have hmod₁ a : crt a ≡ a [MOD Q] := (Nat.chineseRemainder hcop a r).prop.1
  have hmod₂ a : crt a ≡ r [MOD R] := (Nat.chineseRemainder hcop a r).prop.2
  have hm₁ (a j : ℕ) : F (a,j) ≡ a [MOD Q] := by
    change j * N + crt a ≡ a [MOD Q]
    rw [Nat.mul_comm j N]
    exact ((Nat.ModEq.modulus_mul_add (m := N) (a := j) (b := crt a)).of_dvd
      (dvd_mul_right Q R)).trans (hmod₁ a)
  have hm₂ (a j : ℕ) : F (a,j) ≡ r [MOD R] := by
    change j * N + crt a ≡ r [MOD R]
    rw [Nat.mul_comm j N]
    exact ((Nat.ModEq.modulus_mul_add (m := N) (a := j) (b := crt a)).of_dvd
      (dvd_mul_left R Q)).trans (hmod₂ a)
  have hJ : 4 ≤ X / N := (Nat.le_div_iff_mul_le hN).mpr (by simpa [N] using hX)
  have hi : (G ×ˢ Icc 1 J).card ≤
      ((Icc 1 X).filter fun n => Nat.mod n Q ∈ G ∧ n ≡ r [MOD R]).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨a,j⟩ hj
      obtain ⟨ha, hj⟩ := mem_product.mp hj
      obtain ⟨hj1, hjJ⟩ := mem_Icc.mp hj
      have hmod : Nat.mod (F (a,j)) Q = a :=
        (show Nat.mod (F (a,j)) Q = Nat.mod a Q from hm₁ a j).trans (Nat.mod_eq_of_lt (mem_range.mp (hG ha)))
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, hm₂ a j⟩
      · exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_pos hj1 hN) (Nat.le_add_right _ _))
      · have hb : j + 1 ≤ X / N := by dsimp only [J] at hjJ; omega
        calc
          F (a,j) ≤ j * N + N := Nat.add_le_add_left (hcrt a).le _
          _ = (j+1) * N := by rw [Nat.add_mul, one_mul]
          _ ≤ (X / N) * N := Nat.mul_le_mul_right N hb
          _ ≤ X := Nat.div_mul_le_self X N
      · rw [hmod]
        exact ha
    · rintro ⟨a,j⟩ ha ⟨b,k⟩ hb hab
      have ha' := mem_product.mp ha
      have hb' := mem_product.mp hb
      have he := (hm₁ a j).symm.trans (hab ▸ hm₁ b k)
      have hab' : a = b := he.eq_of_lt_of_lt (mem_range.mp (hG ha'.1)) (mem_range.mp (hG hb'.1))
      subst b
      have hjk : j * N = k * N := Nat.add_right_cancel hab
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hN hjk)
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hi
  have hfloor := Nat.lt_floor_add_one ((X : ℝ) / N)
  rw [Nat.floor_div_eq_div] at hfloor
  have hJN : (X : ℝ) / (2 * N) ≤ J := by
    have hJ' : (4 : ℝ) ≤ (X / N : ℕ) := by exact_mod_cast hJ
    have hJe : (J : ℝ) = ((X / N : ℕ) : ℝ) - 1 := by
      exact Nat.cast_sub (by omega : 1 ≤ X / N)
    rw [hJe, show (2 * N : ℝ) = (N : ℝ)*2 by ring, ← div_div]
    linarith
  have hhalf' : (Q : ℝ) / 2 ≤ G.card := by
    have hh : (Q : ℝ) ≤ 2 * G.card := by exact_mod_cast hhalf
    linarith
  have hb : (X : ℝ) / (4 * R) ≤ (G.card : ℝ) * J := by
    calc
      _ = ((Q : ℝ) / 2) * ((X : ℝ) / (2 * N)) := by
        dsimp only [N]
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul hhalf' hJN (by positivity) (by positivity)
  exact hb.trans (by exact_mod_cast hi)

private theorem power_residue_drop {f : ℕ → ℝ} (hf : CoprimeAdditive f)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : f (p^k) ≠ 0) :
    ∃ r : ℕ, ∀ n : ℕ, 0 < n → n ≡ r [MOD p^(k+1)] →
      f (p^((n + 1).factorization p)) - f (p^(n.factorization p)) = -|f (p^k)| := by
  have hp1 : p ∣ p^k := dvd_pow_self _ hk.ne'
  have hpmod {a b : ℕ} (h : a ≡ b [MOD p^(k+1)]) (j : ℕ) (hj : j ≤ k+1) :
      p^j ∣ a ↔ p^j ∣ b := by
    have hh := h.of_dvd (pow_dvd_pow p hj)
    exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)),
      fun h => Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩
  have hvaluation {n : ℕ} (hn : 0 < n) (hm : n ≡ p^k [MOD p^(k+1)]) :
      n.factorization p = k := by
    apply le_antisymm
    · have hndvd : ¬ p^(k+1) ∣ n := by
        intro hh
        have he := (hp.pow_dvd_iff_le_factorization (pow_pos hp.pos k).ne').mp
          ((hpmod hm _ le_rfl).mp hh)
        rw [Nat.factorization_pow_self hp] at he
        omega
      exact Nat.le_of_lt_succ (cappedValuation_lt hp hndvd)
    · exact (hp.pow_dvd_iff_le_factorization hn.ne').mp ((hpmod hm _ (by omega)).mpr dvd_rfl)
  have hzero {n : ℕ} (hn : 0 < n) (h : ¬ p ∣ n) : n.factorization p = 0 := by
    exact Nat.eq_zero_of_not_pos fun hh => h ((hp.dvd_iff_one_le_factorization hn.ne').mpr hh)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · refine ⟨p^k - 1, fun n hn hm => ?_⟩
    have he : p^k - 1 + 1 = p^k := by have := pow_pos hp.pos k; omega
    have hsucc := hm.add_right 1
    rw [he] at hsucc
    have hval := hvaluation (Nat.succ_pos n) hsucc
    have hnval : ¬ p ∣ n := by
      intro hd
      have h₁ : p ∣ n + 1 := by
        simpa using (hpmod hsucc 1 (by omega)).mpr (by simpa using hp1)
      have ht := Nat.dvd_sub h₁ hd
      exact hp.not_dvd_one (by simpa using ht)
    rw [hval, hzero hn hnval, pow_zero, additive_one hf, sub_zero, abs_of_neg hneg, neg_neg]
  · refine ⟨p^k, fun n hn hm => ?_⟩
    have hval := hvaluation hn hm
    have hnext : ¬ p ∣ n+1 := by
      intro hd
      have h₁ : p ∣ n := by
        simpa using (hpmod hm 1 (by omega)).mpr (by simpa using hp1)
      have ht := Nat.dvd_sub hd h₁
      exact hp.not_dvd_one (by simpa using ht)
    rw [hval, hzero (Nat.succ_pos n) hnext, pow_zero, additive_one hf, zero_sub, abs_of_pos hpos]

private theorem additive_sum_primesLE {f : ℕ → ℝ} (hf : CoprimeAdditive f)
    {n X : ℕ} (hn : 0 < n) (hnX : n ≤ X) :
    f n = ∑ p ∈ Nat.primesLE X, f (p ^ n.factorization p) := by
  rw [additive_prime_factors hf hn]
  apply sum_subset
  · intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hpd).trans hnX, hpp⟩
  · intro p hp hnot
    have hdiv : ¬ p ∣ n := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2, hd, hn.ne'⟩)
    have hval : n.factorization p = 0 := by
      apply Nat.eq_zero_of_not_pos
      exact fun h => hdiv (((Nat.mem_primesLE.mp hp).2.dvd_iff_one_le_factorization hn.ne').mpr h)
    rw [hval, pow_zero, additive_one hf]

private theorem tail_decomposition {h : ℕ → ℝ} (hh : CoprimeAdditive h)
    {n X P p E : ℕ} (hn : 0 < n) (hX : n ≤ X) (hp : p ∈ Nat.primesLE P) (hPX : P ≤ X)
    (hsmall : ∀ q ∈ (Nat.primesLE P).erase p, ¬ q^E ∣ n)
    (hsq : ∀ q ∈ Nat.primesLE X, P < q → ¬ q^2 ∣ n)
    (hlarge : ∀ q ∈ Nat.primesLE X, P < q → 1 < |h q| → ¬ q ∣ n) :
    h n = cappedPrimePart h ((Nat.primesLE P).erase p) E n + h (p^n.factorization p) +
      additiveOn ((Nat.primesLE X).filter fun q => P < q ∧ |h q| ≤ 1) h n := by
  let S := (Nat.primesLE P).erase p
  let T := (Nat.primesLE X).filter fun q => P < q ∧ |h q| ≤ 1
  have hS : S ⊆ Nat.primesLE X := by
    intro q hq
    obtain ⟨hqP, hprime⟩ := Nat.mem_primesLE.mp (mem_erase.mp hq).2
    exact Nat.mem_primesLE.mpr ⟨hqP.trans hPX, hprime⟩
  have hpX : p ∈ Nat.primesLE X :=
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hPX, (Nat.mem_primesLE.mp hp).2⟩
  have he n' : (Nat.primesLE X).filter (fun q => q ∈ S ∧ n' q) = S.filter n' := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h.1, h⟩⟩
  have hT : ∀ q ∈ T, q.Prime := fun q hq => (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
  have h₁ : cappedPrimePart h S E n = ∑ q ∈ Nat.primesLE X,
      if q ∈ S then h (q ^ cappedValuation q E n) else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext q; exact (mem_filter.trans ⟨And.right, fun h => ⟨hS h, h⟩⟩).symm) fun _ _ => rfl
  have h₂ : h (p^n.factorization p) =
      ∑ q ∈ Nat.primesLE X, if q = p then h (q^n.factorization q) else 0 := by
    rw [sum_eq_single_of_mem p hpX (fun q _ hq => ite_eq_right hq)]
    simp
  have h₃ : additiveOn T h n =
      ∑ q ∈ Nat.primesLE X, if q ∈ T ∧ q ∣ n then h q else 0 := by
    rw [additiveOn_eq_sum_dvd hT h hn, ← sum_filter]
    congr 1
    ext q
    simp only [mem_filter, T]
    tauto
  change h n = cappedPrimePart h S E n + h (p ^ n.factorization p) + additiveOn T h n
  rw [additive_sum_primesLE hh hn hX, h₁, h₂, h₃, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hprime := (Nat.mem_primesLE.mp hq).2
  have hpP := (Nat.mem_primesLE.mp hp).1
  by_cases hqp : q = p
  · subst q
    have hpS : p ∉ S := fun hp => (mem_erase.mp hp).1 rfl
    have hpT : p ∉ T := fun hu => (not_lt_of_ge hpP) (mem_filter.mp hu).2.1
    simp [hpS, hpT]
  · by_cases hqP : q ≤ P
    · have hqS : q ∈ S := mem_erase.mpr ⟨hqp, Nat.mem_primesLE.mpr ⟨hqP, hprime⟩⟩
      have hqT : q ∉ T := fun hu => (not_lt_of_ge hqP) (mem_filter.mp hu).2.1
      simp [hqS, hqp, hqT, cappedValuation, hsmall q hqS]
    · have hPq := lt_of_not_ge hqP
      have hqS : q ∉ S := fun hu => hqP (Nat.mem_primesLE.mp (mem_erase.mp hu).2).1
      by_cases hd : q ∣ n
      · have hbound : |h q| ≤ 1 := le_of_not_gt fun he => hlarge q hq hPq he hd
        have hqT : q ∈ T := mem_filter.mpr ⟨hq, hPq, hbound⟩
        have hval : n.factorization q = 1 := le_antisymm
          (Nat.le_of_lt_succ (cappedValuation_lt hprime (hsq q hq hPq)))
          ((hprime.dvd_iff_one_le_factorization hn.ne').mp hd)
        simp [hqS, hqp, hqT, hd, hval]
      · have hval : n.factorization q = 0 := Nat.eq_zero_of_not_pos fun he =>
          hd ((hprime.dvd_iff_one_le_factorization hn.ne').mpr he)
        simp [hqS, hqp, hd, hval, additive_one hh]

private theorem truncated_mask (X : ℕ) (S : Finset ℕ) (v : ℕ → ℝ)
    (hS : S ⊆ Nat.primesLE X) (n : ℕ) :
    truncatedAdditive X (fun p => if p ∈ S then v p else 0) n = additiveOn S v n := by
  unfold truncatedAdditive additiveOn
  rw [← sum_filter]
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hS h.2⟩, h.2⟩⟩

private theorem variance_mask {X : ℕ} {S : Finset ℕ} (v : ℕ → ℝ)
    (hS : S ⊆ Nat.primesLE X) :
    primeVariance X (fun p => if p ∈ S then v p else 0) = primeVarianceOn S v := by
  unfold primeVariance primeVarianceOn
  symm
  calc
    _ = ∑ p ∈ S, (if p ∈ S then v p else 0)^2 / (p : ℝ) :=
      sum_congr rfl fun p hp => by rw [ite_eq_left hp]
    _ = _ := sum_subset hS fun p _ hp => by simp [hp]

private theorem mean_mask {X : ℕ} {S : Finset ℕ} (v : ℕ → ℝ)
    (hS : S ⊆ Nat.primesLE X) :
    primeMean X (fun p => if p ∈ S then v p else 0) = primeMeanOn S v := by
  unfold primeMean primeMeanOn
  symm
  calc
    _ = ∑ p ∈ S, (if p ∈ S then v p else 0) / (p : ℝ) :=
      sum_congr rfl fun p hp => by rw [ite_eq_left hp]
    _ = _ := sum_subset hS fun p _ hp => by simp [hp]

theorem eq_const_mul_log_of_convergent {f : ℕ → ℝ} (hf : CoprimeAdditive f)
    (hdesc : HasDensity (descents f) 0) {c : ℝ}
    (hc : ∃ M : ℝ, ∀ X : ℕ, cappedCost f X 1 c ≤ M) :
    ∀ n > 0, f n = c * Real.log (n : ℝ) := by
  let h := residual f c
  have hh : CoprimeAdditive h := additive_sub_log hf c
  suffices hpow : ∀ p, p.Prime → ∀ k > 0, h (p^k) = 0 by
    intro n hn
    have he : h n = 0 := by
      rw [additive_prime_factors hh hn]
      apply sum_eq_zero
      intro p hp
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      exact hpow p hprime _ ((hprime.dvd_iff_one_le_factorization hn.ne').mp hdiv)
    exact sub_eq_zero.mp he
  intro p hp k hk
  by_contra ha
  let a := |h (p^k)|
  let R := p^(k+1)
  have ha0 : 0 < a := abs_pos.mpr ha
  have hR : 0 < R := pow_pos hp.pos _
  obtain ⟨C, hC, hTK⟩ := Moments.turan_kubilius_second_moment
  let B := 3 + 16 * C / a^2
  have hB : 0 < B := by dsimp only [B]; positivity
  let η := 1 / (32 * (R : ℝ))
  have hη : 0 < η := by positivity
  let δ := η / (8 * B)
  have hδ : 0 < δ := by positivity
  have hcost : ∃ M, ∀ X, cappedCost h X 1 0 ≤ M := by
    simpa only [cappedCost, h, residual, zero_mul, sub_zero] using hc
  obtain ⟨P₀, htail⟩ := prime_series_tail hcost hδ
  let P := max p P₀
  have hpP : p ∈ Nat.primesLE P := Nat.mem_primesLE.mpr ⟨le_max_left _ _, hp⟩
  let S := (Nat.primesLE P).erase p
  have hS q (hq : q ∈ S) : q.Prime := (Nat.mem_primesLE.mp (mem_erase.mp hq).2).2
  obtain ⟨E, _, hE⟩ := choose_power_cutoff S hS hδ
  let Q := ∏ q ∈ S, q^E
  have hQ : 0 < Q := prod_pos fun q hq => pow_pos (hS q hq).pos _
  have hdQ q (hq : q ∈ S) : q^E ∣ Q := dvd_prod_of_mem _ hq
  have hcop : Q.Coprime R := Nat.Coprime.prod_left fun q hq =>
    (((Nat.coprime_primes (hS q hq) hp).mpr (mem_erase.mp hq).1).pow_left _).pow_right _
  obtain ⟨r, hr⟩ := power_residue_drop hh hp hk ha
  let g := cappedPrimePart h S E
  let G := (range Q).filter fun r => g (r + 1) ≤ g r
  have hhalf : Q ≤ 2 * G.card := half_nonincreasing_residues h hS hdQ
  have hloglim : Tendsto (fun n : ℕ => c * (Real.log (↑(n+1) : ℝ) - Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    push_cast
    simpa only [mul_zero] using Real.tendsto_log_nat_add_one_sub_log.const_mul c
  obtain ⟨N₀, hlog⟩ := eventually_atTop.mp ((hloglim.abs).eventually
    (eventually_lt_nhds (show 0 < a/4 by positivity)))
  have hcount := descent_count hdesc
  have hnlim : Tendsto (fun X : ℕ => (N₀ : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨X, hX, hPX, hQR, hdes, hN₀⟩ :=
    ((eventually_ge_atTop (1:ℕ)).and ((eventually_ge_atTop P).and
    ((eventually_ge_atTop (4*(Q*R))).and
    ((hcount.eventually (eventually_lt_nhds hη)).and
      (hnlim.eventually (eventually_lt_nhds hη)))))).exists
  let Y := X + 1
  let U := (Nat.primesLE Y).filter fun q => P < q
  let T := U.filter fun q => |h q| ≤ 1
  let V := U.filter fun q => 1 < |h q|
  let z := additiveOn T h
  let m := primeMeanOn T h
  have hTs : T ⊆ Nat.primesLE Y := (filter_subset _ _).trans (filter_subset _ _)
  have hψ : (∑ q ∈ U, (min ((h q)^2) 1 / (q : ℝ) + 1/(q : ℝ)^2)) < δ :=
    htail U fun q hq => ⟨(le_max_right _ _).trans_lt (mem_filter.mp hq).2,
      (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2⟩
  have htailSq : (∑ q ∈ U, 1/(q : ℝ)^2) < δ :=
    (sum_le_sum fun q _ => le_add_of_nonneg_left
      (div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg q))).trans_lt hψ
  have htailV : primeMass V < δ := by
    have hb : (∑ q ∈ V, (min ((h q)^2) 1 / (q : ℝ) + 1/(q : ℝ)^2)) ≤ _ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q _ _ => add_nonneg (div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)) (by positivity))
    refine lt_of_le_of_lt ?_ (hb.trans_lt hψ)
    apply sum_le_sum
    intro q hq
    have hq' : 1 < |h q| := (mem_filter.mp hq).2
    have hsq : 1 ≤ (h q)^2 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one hq'.le 2
    rw [min_eq_right hsq]
    exact le_add_of_nonneg_right (by positivity)
  have htailT : primeVarianceOn T h < δ := by
    have hb : (∑ q ∈ T, (min ((h q)^2) 1 / (q : ℝ) + 1/(q : ℝ)^2)) ≤ _ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q _ _ => add_nonneg (div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)) (by positivity))
    refine lt_of_le_of_lt ?_ (hb.trans_lt hψ)
    apply sum_le_sum
    intro q hq
    have hs : (h q)^2 ≤ 1 := by
      have hb : |h q| ≤ 1 := (mem_filter.mp hq).2
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [min_eq_left hs]
    exact le_add_of_nonneg_right (by positivity)
  let e₀ n : ℝ := if ∃ q ∈ S, q^E ∣ n then 1 else 0
  let e₁ n : ℝ := if ∃ q ∈ U, q^2 ∣ n then 1 else 0
  let e₂ n : ℝ := if ∃ q ∈ V, q ∣ n then 1 else 0
  let e n := e₀ n + e₁ n + e₂ n + (16 / a^2) * (z n - m)^2
  have he₀ := intervalMean_any_dvd_le Y S (fun q => q^E) (fun q hq => pow_pos (hS q hq).pos _)
  have he₁ := intervalMean_any_dvd_le Y U (fun q => q^2) (fun q hq =>
    pow_pos (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos _)
  have he₂ := intervalMean_any_dvd_le Y V id (fun q hq =>
    (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.pos)
  have hmoment := hTK Y (by omega : 1 ≤ Y) (fun q => if q ∈ T then h q else 0)
  simp only [truncated_mask Y T h hTs, mean_mask h hTs, variance_mask h hTs] at hmoment
  change intervalMean Y (fun n => (z n - m)^2) ≤ C * primeVarianceOn T h at hmoment
  push_cast at he₀ he₁
  have heY : intervalMean Y e ≤ B * δ := by
    dsimp only [e]
    rw [intervalMean_add, intervalMean_add, intervalMean_add, intervalMean_mul]
    have hs₀ : intervalMean Y e₀ ≤ δ := he₀.trans hE.le
    have hs₁ : intervalMean Y e₁ ≤ δ := he₁.trans htailSq.le
    have hs₂ : intervalMean Y e₂ ≤ δ := he₂.trans htailV.le
    have hs₃ := mul_le_mul_of_nonneg_left
      (hmoment.trans (mul_le_mul_of_nonneg_left htailT.le hC.le))
      (show 0 ≤ 16 / a^2 by positivity)
    calc
      _ ≤ δ + δ + δ + 16 / a^2 * (C*δ) := add_le_add (add_le_add (add_le_add hs₀ hs₁) hs₂) hs₃
      _ = B*δ := by dsimp only [B]; ring
  have hepos n : 0 ≤ e n := by
    dsimp only [e, e₀, e₁, e₂]
    split_ifs <;> positivity
  have hegood {n : ℕ} (hn : 0 < n) (hnY : n ≤ Y) (he : e n < 1) :
      h n = g n + h (p^n.factorization p) + z n ∧ |z n - m| < a/4 := by
    have he0 : ∀ q ∈ S, ¬ q^E ∣ n := by
      intro q hq hd
      dsimp only [e, e₀, e₁, e₂] at he
      rw [ite_eq_left (show ∃ q ∈ S, q^E ∣ n from ⟨q, hq, hd⟩)] at he
      split_ifs at he <;> nlinarith only [he, show 0 ≤ (16/a^2)*(z n-m)^2 by positivity]
    have he1 : ∀ q ∈ Nat.primesLE Y, P < q → ¬ q^2 ∣ n := by
      intro q hq hP hd
      dsimp only [e, e₀, e₁, e₂] at he
      rw [ite_eq_left (show ∃ q ∈ U, q^2 ∣ n from ⟨q, mem_filter.mpr ⟨hq, hP⟩, hd⟩)] at he
      split_ifs at he <;> nlinarith only [he, show 0 ≤ (16/a^2)*(z n-m)^2 by positivity]
    have he2 : ∀ q ∈ Nat.primesLE Y, P < q → 1 < |h q| → ¬ q ∣ n := by
      intro q hq hP hbig hd
      dsimp only [e, e₀, e₁, e₂] at he
      rw [ite_eq_left (show ∃ q ∈ V, q ∣ n from
        ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hq, hP⟩, hbig⟩, hd⟩)] at he
      split_ifs at he <;> nlinarith only [he, show 0 ≤ (16/a^2)*(z n-m)^2 by positivity]
    refine ⟨?_, ?_⟩
    · have heq := tail_decomposition hh hn hnY hpP (hPX.trans (Nat.le_succ X)) he0 he1 he2
      have hT : ((Nat.primesLE Y).filter fun q => P < q ∧ |h q| ≤ 1) = T := by
        ext q
        simp only [T, U, mem_filter]
        tauto
      rw [hT] at heq
      exact heq
    · have he' : (16/a^2)*(z n-m)^2 < 1 := by
        dsimp only [e, e₀, e₁, e₂] at he
        split_ifs at he <;> linarith
      by_contra! hc'
      have hsq := pow_le_pow_left₀ (show 0 ≤ a/4 by positivity) hc' 2
      rw [sq_abs] at hsq
      have ht := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 16/a^2 by positivity)
      have hmul : (16/a^2)*(a/4)^2 = 1 := by
        field_simp
        ring
      linarith only [ht, he', hmul]
  let A (n : ℕ) : Prop := Nat.mod n Q ∈ G ∧ n ≡ r [MOD R]
  have hpoint n (hn : n ∈ Icc 1 X) :
      (if A n then (1 : ℝ) else 0) ≤
        (if n ∈ descents f then 1 else 0) + (if n < N₀ then 1 else 0) + e n + e (n+1) := by
    have hpos : 0 < n := (mem_Icc.mp hn).1
    by_cases hA : A n
    · rw [ite_eq_left hA]
      by_cases h₀ : n ∈ descents f
      · rw [ite_eq_left h₀]
        split_ifs <;> linarith only [hepos n, hepos (n+1)]
      · rw [ite_eq_right h₀, zero_add]
        by_cases hN : n < N₀
        · rw [ite_eq_left hN]
          linarith only [hepos n, hepos (n+1)]
        · rw [ite_eq_right hN, zero_add]
          by_contra! hbad
          have h₁ := hegood hpos (by have := (mem_Icc.mp hn).2; omega) (by linarith [hepos (n+1)] : e n < 1)
          have h₂ := hegood (Nat.succ_pos n) (by have := (mem_Icc.mp hn).2; omega)
            (by linarith [hepos n] : e (n+1) < 1)
          have hg : g (n+1) ≤ g n := by
            let j := Nat.mod n Q
            have hj : n ≡ j [MOD Q] := (Nat.mod_modEq _ _).symm
            have hneg := (mem_filter.mp hA.1).2
            change g (j+1) ≤ g j at hneg
            have hadd := cappedPrimePart_modEq h hS hdQ (hj.add_right 1)
            have heq := cappedPrimePart_modEq h hS hdQ hj
            exact hadd.trans_le (hneg.trans_eq heq.symm)
          have hdrop := hr n hpos hA.2
          have hfneq : f n ≤ f (n+1) := le_of_not_gt fun ht => h₀ ⟨hpos, ht⟩
          have hlog' := (abs_lt.mp (hlog n (le_of_not_gt hN))).2
          have heq (m : ℕ) := show h m = f m - c * Real.log (m : ℝ) by rfl
          have hz₁ := (abs_lt.mp h₁.2).1
          have hz₂ := (abs_lt.mp h₂.2).2
          change h (p^(n+1).factorization p) - h (p^n.factorization p) = -a at hdrop
          nlinarith only [h₁.1, h₂.1, hg, hdrop, hfneq, hlog', heq n, heq (n+1), hz₁, hz₂, ha0]
    · rw [ite_eq_right hA]
      split_ifs <;> linarith only [hepos n, hepos (n+1)]
  have hcand := two_residue_count (G := G) (r := r) (filter_subset _ _) hQ hR hcop hhalf hQR
  have hlower : 1 / (4 * (R : ℝ)) ≤ intervalMean X (fun n => if A n then 1 else 0) := by
    unfold intervalMean
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    exact (le_div_iff₀ (show 0 < (X : ℝ) by positivity)).mpr (by
      calc
        _ = (X : ℝ)/(4*R) := by ring
        _ ≤ _ := hcand)
  have hub := intervalMean_mono hpoint
  simp only [intervalMean_add] at hub
  have hsmallN : intervalMean X (fun n => if n < N₀ then 1 else 0) < η := by
    refine lt_of_le_of_lt ?_ hN₀
    unfold intervalMean
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (card_le_card (show (Icc 1 X).filter (· < N₀) ⊆ range N₀ from
      fun n hn => mem_range.mpr (mem_filter.mp hn).2)).trans_eq (card_range _)
  have hsums j (hj : j ≤ 1) : intervalMean X (fun n => e (n+j)) ≤ 2 * (B * δ) := by
    have hs := sum_shift_le (Icc 1 X) (Icc 1 Y) j e (fun n hn => by
      obtain ⟨hl, hu⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨by omega, by omega⟩) (fun n _ => hepos n)
    have hxy : (Y : ℝ) ≤ 2 * X := by dsimp only [Y]; push_cast; norm_cast; omega
    have hy : 0 < (Y : ℝ) := by positivity
    have hx : 0 < (X : ℝ) := by positivity
    have he' := (div_le_iff₀ hy).mp (show (∑ n ∈ Icc 1 Y, e n) / (Y : ℝ) ≤ B * δ from by
      simpa only [intervalMean, one_div_mul_eq_div] using heY)
    unfold intervalMean
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hx).mpr
    have hmult := mul_le_mul_of_nonneg_left hxy (show 0 ≤ B*δ by positivity)
    exact hs.trans (he'.trans (by nlinarith only [hmult]))
  have hdes' : intervalMean X (fun n => if n ∈ descents f then 1 else 0) < η := by
    simpa only [intervalMean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      one_div_mul_eq_div] using hdes
  have hδB : B * δ = η/8 := by
    dsimp only [δ]
    field_simp
  have h0 := hsums 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := hsums 1 le_rfl
  have hb : 1 / (4 * (R : ℝ)) = 8 * η := by dsimp only [η]; ring
  linarith only [hlower, hub, h0, h1, hdes', hsmallN, hδB, hb, hη]

/-! The divergent case. Large coefficients can be unbounded even after
normalization. Clip them individually and estimate the error from clipping
their sum, separating integers divisible by two or more exceptional primes. -/

private theorem intervalMean_sum {ι : Type*} (X : ℕ) (S : Finset ι)
    (v : ι → ℕ → ℝ) :
    intervalMean X (fun n => ∑ p ∈ S, v p n) = ∑ p ∈ S, intervalMean X (v p) := by
  unfold intervalMean
  simp only [mul_sum]
  exact sum_comm

private theorem clamp_sub_abs {L : ℝ} (hL : 0 ≤ L) (x y : ℝ) :
    |clamp L x - clamp L y| ≤ 2 * L := by
  rw [abs_le]
  have hx := abs_le.mp (clamp_abs hL x)
  have hy := abs_le.mp (clamp_abs hL y)
  constructor <;> linarith

private theorem abs_clamp_eq_min {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    |clamp L x| = min L |x| := by
  rcases le_total 0 x with hx | hx
  · have hm := le_min hL hx
    rw [abs_of_nonneg hx, clamp, max_eq_right ((neg_nonpos.mpr hL).trans hm), abs_of_nonneg hm]
  · rw [abs_of_nonpos hx, clamp, min_eq_right (hx.trans hL)]
    rcases le_total (-L) x with h | h
    · rw [max_eq_right h, abs_of_nonpos hx, min_eq_right (by linarith)]
    · rw [max_eq_left h, abs_of_nonpos (neg_nonpos.mpr hL), neg_neg, min_eq_left (by linarith)]

private theorem sq_add_bound (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
  nlinarith only [sq_nonneg (x-y)]

private theorem square_le_scale_fourth (x L : ℝ) (hL : 0 < L) :
    x^2 ≤ L + x^4/L := by
  rcases le_total (x^2) L with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · exact ((le_div_iff₀ hL).2 (show x^2 * L ≤ x^4 by
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)])).trans
      (le_add_of_nonneg_left hL.le)

private theorem intervalMean_prime_pairs {X : ℕ} (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    intervalMean X (fun n =>
      ((T.filter (· ∣ n)).card : ℝ) * (((T.filter (· ∣ n)).card : ℝ) - 1)) ≤
      (primeMass T)^2 := by
  have he (n : ℕ) :
      (∑ p ∈ T, ∑ q ∈ T.erase p, (if p*q ∣ n then 1 else 0 : ℝ)) =
        ((T.filter (· ∣ n)).card : ℝ) * (((T.filter (· ∣ n)).card : ℝ) - 1) := by
    calc
      _ = ∑ p ∈ T.filter (· ∣ n), ∑ q ∈ (T.filter (· ∣ n)).erase p, (1 : ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases hpn : p ∣ n
        · rw [ite_eq_left hpn, ← filter_erase, sum_filter]
          apply sum_congr rfl
          intro q hq
          have hh := mem_erase.mp hq
          have hcop : p.Coprime q := (Nat.coprime_primes (hT p hp) (hT q hh.2)).mpr hh.1.symm
          have hd : p*q ∣ n ↔ q ∣ n :=
            ⟨fun h => (dvd_mul_left q p).trans h, hcop.mul_dvd_of_dvd_of_dvd hpn⟩
          simp only [hd]
        · rw [ite_eq_right hpn]
          exact sum_eq_zero fun q _ => ite_eq_right fun h => hpn ((dvd_mul_right p q).trans h)
      _ = ∑ _p ∈ T.filter (· ∣ n), (((T.filter (· ∣ n)).card : ℝ) - 1) := by
        apply sum_congr rfl
        intro p hp
        simp [cast_card_erase_of_mem hp]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  simp_rw [← he, intervalMean_sum]
  calc
    _ ≤ ∑ p ∈ T, ∑ q ∈ T.erase p, 1 / ((p*q : ℕ) : ℝ) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq =>
        intervalMean_dvd_le X (mul_pos (hT p hp).pos (hT q (mem_erase.mp hq).2).pos)
    _ ≤ ∑ p ∈ T, ∑ q ∈ T, (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
      apply sum_le_sum
      intro p hp
      simp only [Nat.cast_mul, one_div, mul_inv_rev, mul_comm ((p : ℝ)⁻¹)]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [primeMass, pow_two, sum_mul]; simp_rw [mul_sum]

private theorem clamp_single_error {L : ℝ} (hL : 1 ≤ L) (u v : ℝ) :
    (clamp L (u+v) - (u+clamp L v))^2 ≤
      (20/L) * u^4 + (if L/2 < |v| then 4*L else 0) := by
  have hL0 : 0 < L := by linarith
  have hsq : (clamp L (u+v) - (u+clamp L v))^2 ≤ 4 * u^2 := by
    have he : |clamp L (u+v) - (u+clamp L v)| ≤ 2*|u| := by
      have hh := clamp_lipschitz L (u+v) v
      rw [add_sub_cancel_right] at hh
      have ht := abs_sub (clamp L (u+v) - clamp L v) u
      rw [show clamp L (u+v) - (u+clamp L v) =
        clamp L (u+v) - clamp L v - u by ring,
        show 2*|u| = |u| + |u| by ring]
      exact ht.trans (add_le_add_left hh _)
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    norm_num at hh
    exact hh
  split_ifs with hv
  · have hh := square_le_scale_fourth u L hL0
    have hpos : 0 ≤ u^4/L := by positivity
    rw [show 20/L * u^4 = 20*(u^4/L) by ring]
    linarith only [hsq, hh, hpos]
  · by_cases hu : |u| ≤ L/2
    · have h := (abs_add_le u v).trans (add_le_add hu (le_of_not_gt hv))
      rw [show L/2+L/2 = L by ring] at h
      have hv' : |v| ≤ L := (le_of_not_gt hv).trans (by linarith)
      rw [clamp_of_abs_le h, clamp_of_abs_le hv', sub_self]
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
      positivity
    · have hU : L^2/4 ≤ u^2 := by
        have hh := pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) (le_of_not_ge hu) 2
        rw [sq_abs] at hh
        nlinarith only [hh]
      have hfour : 4*u^2 ≤ 16/L * u^4 := by
        have hh := mul_le_mul_of_nonneg_left hU (sq_nonneg u)
        have hl := mul_le_mul_of_nonneg_right hL hL0.le
        have hm := mul_le_mul_of_nonneg_right hl (sq_nonneg u)
        rw [show 16/L*u^4 = (16*u^4)/L by ring]
        exact (le_div_iff₀ hL0).2 (by nlinarith only [hh, hm])
      rw [show 16/L*u^4 = 16*(u^4/L) by ring] at hfour
      rw [show 20/L*u^4 = 20*(u^4/L) by ring, add_zero]
      linarith only [hsq, hfour, show 0 ≤ u^4/L by positivity]

private theorem additiveOn_split {P S : Finset ℕ} (hS : S ⊆ P)
    (v : ℕ → ℝ) (n : ℕ) :
    additiveOn P v n = additiveOn S v n + additiveOn (P \ S) v n := by
  unfold additiveOn
  have hsub : n.primeFactors.filter (· ∈ S) ⊆ n.primeFactors.filter (· ∈ P) :=
    fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hS (mem_filter.mp hp).2⟩
  rw [← sum_sdiff hsub, add_comm]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private theorem clamp_tail_error {L : ℝ} (hL : 1 ≤ L)
    (T : Finset ℕ) (r : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    let k := ((n.primeFactors.filter (· ∈ T)).card : ℝ)
    (clamp L (u + additiveOn T r n) - (u + additiveOn T (fun p => clamp L (r p)) n))^2 ≤
      (20/L)*u^4 + 4*L*(if ∃ p ∈ T.filter (fun p => L/2 < |r p|), p ∣ n then 1 else 0) +
        20*L^2*(k*(k-1)) := by
  let Q := n.primeFactors.filter (· ∈ T)
  let k := (Q.card : ℝ)
  let J : ℝ := if ∃ p ∈ T.filter (fun p => L/2 < |r p|), p ∣ n then 1 else 0
  let v := ∑ p ∈ Q, clamp L (r p)
  let F := clamp L (u + ∑ p ∈ Q, r p)
  have hL0 : 0 < L := by linarith
  change (F - (u+v))^2 ≤ (20/L)*u^4 + 4*L*J + 20*L^2*(k*(k-1))
  have hJ : 0 ≤ J := by unfold J; split_ifs <;> norm_num
  by_cases hQ : Q.card ≤ 1
  · rcases Q.eq_empty_or_nonempty with h | h
    · have he := clamp_single_error hL u 0
      rw [abs_zero, ite_eq_right (not_lt_of_ge (show 0 ≤ L/2 by positivity))] at he
      simp only [F, v, k, h, sum_empty, card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hh : clamp L 0 = 0 := clamp_of_abs_le (by simpa using hL0.le)
      simpa only [hh, add_zero] using
        he.trans (le_add_of_nonneg_right (show 0 ≤ 4*L*J by positivity))
    · obtain ⟨p, hp⟩ := card_eq_one.mp (le_antisymm hQ (card_pos.mpr h))
      have he := clamp_single_error hL u (r p)
      have hbig : (if L/2 < |r p| then 4*L else 0) ≤ 4*L*J := by
        split_ifs with hb
        · have hmem : p ∈ Q := by simp [hp]
          obtain ⟨hpN, hpT⟩ := mem_filter.mp hmem
          have hdiv := (Nat.mem_primeFactors.mp hpN).2.1
          simp only [J, ite_eq_left (show ∃ q ∈ T.filter (fun q => L/2 < |r q|), q ∣ n from
            ⟨p, mem_filter.mpr ⟨hpT, hb⟩, hdiv⟩), mul_one, le_refl]
        · positivity
      simpa only [F, v, k, hp, sum_singleton, card_singleton, Nat.cast_one, sub_self,
        mul_zero, add_zero] using he.trans (add_le_add_right hbig _)
  · have hk : 2 ≤ k := by
      change (2 : ℝ) ≤ (Q.card : ℝ)
      exact_mod_cast (show 2 ≤ Q.card by omega)
    have hv : |v| ≤ L*k := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ p ∈ Q, L := sum_le_sum fun p _ => clamp_abs hL0.le (r p)
        _ = _ := by simp [k, mul_comm]
    have hF : |F| ≤ L := clamp_abs hL0.le _
    have hav : |F-v| ≤ 2*L*k := by
      have hh := (abs_sub F v).trans (add_le_add hF hv)
      have hk' : L ≤ L*k := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ k by linarith) hL0.le
      linarith only [hh, hk']
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hav 2
    rw [sq_abs] at hsq
    have he : (F - (u+v))^2 ≤ 8*L^2*k^2 + 2*u^2 := by
      nlinarith only [sq_add_bound (F-v) (-u), hsq]
    have hu := square_le_scale_fourth u L hL0
    have hh : 2*L ≤ 2*L^2*k^2 := by
      have h₁ := mul_le_mul_of_nonneg_right hL hL0.le
      have h₂ : 1 ≤ k^2 := by nlinarith only [hk, sq_nonneg (k-1)]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg L)
      nlinarith only [h₁, h₃]
    have hk' : k^2 ≤ 2*(k*(k-1)) := by
      nlinarith only [mul_nonneg (show 0 ≤ k by positivity) (show 0 ≤ k-2 by linarith)]
    have hm := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 10*L^2 by positivity)
    rw [show 20/L*u^4 = 20*(u^4/L) by ring]
    nlinarith only [he, hu, hh, hm, hJ, show 0 ≤ 4*L*J by positivity,
      show 0 ≤ u^4/L by positivity]

set_option maxHeartbeats 1000000 in
private theorem intervalMean_clamp_error {X : ℕ} {L : ℝ} (hL : 2 ≤ L)
    {S : Finset ℕ} (hS : S ⊆ Nat.primesLE X) (r : ℕ → ℝ)
    (hr : ∀ p ∈ S, |r p| ≤ 1) :
    let T := Nat.primesLE X \ S
    let a p := clamp L (r p)
    let m := primeMean X a
    let u n := additiveOn S r n - m
    intervalMean X (fun n => (clamp L (truncatedAdditive X r n - m) -
      (truncatedAdditive X a n - m))^2) ≤
      (20/L)*intervalMean X (fun n => (u n)^4) +
        (16/L)*primeVariance X a + 20*L^2*(primeMass T)^2 := by
  dsimp only
  let P := Nat.primesLE X
  let T := P \ S
  let a p := clamp L (r p)
  let m := primeMean X a
  let u n := additiveOn S r n - m
  let B := T.filter (fun p => L/2 < |r p|)
  have hL0 : 0 < L := by linarith
  have haS : ∀ p ∈ S, a p = r p := fun p hp =>
    clamp_of_abs_le ((hr p hp).trans (by linarith))
  have hsplit n : truncatedAdditive X a n = additiveOn S r n + additiveOn T a n := by
    rw [truncatedAdditive, additiveOn_split hS]
    congr 1
    exact sum_congr rfl fun p hp => haS p (mem_filter.mp hp).2
  have hcard n (hn : 0 < n) :
      n.primeFactors.filter (· ∈ T) = T.filter (· ∣ n) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.2, h.1.2.1⟩, fun h =>
      ⟨⟨(Nat.mem_primesLE.mp (mem_sdiff.mp h.1).1).2, h.2, hn.ne'⟩, h.1⟩⟩
  have hpoint n (hn : n ∈ Icc 1 X) :
      (clamp L (truncatedAdditive X r n - m) - (truncatedAdditive X a n - m))^2 ≤
        (20/L)*(u n)^4 + 4*L*(if ∃ p ∈ B, p ∣ n then 1 else 0) +
          20*L^2*(((T.filter (· ∣ n)).card : ℝ)*(((T.filter (· ∣ n)).card : ℝ)-1)) := by
    have he := clamp_tail_error (show 1 ≤ L by linarith) T r n (u n)
    dsimp only at he
    rw [hcard n (mem_Icc.mp hn).1] at he
    rw [hsplit, truncatedAdditive, additiveOn_split hS]
    simpa only [u, sub_add_eq_add_sub] using he
  have hbound := intervalMean_mono hpoint
  rw [intervalMean_add, intervalMean_add, intervalMean_mul, intervalMean_mul,
    intervalMean_mul] at hbound
  have hmass := intervalMean_any_dvd_le X B id (fun p hp =>
    (Nat.mem_primesLE.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2.pos)
  have hbig : (L^2/4)*primeMass B ≤ primeVariance X a := by
    unfold primeMass primeVariance primeVarianceOn
    rw [mul_sum]
    refine (sum_le_sum (fun p hp => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sdiff_subset)
        (fun p _ _ => by positivity))
    have hr' := (mem_filter.mp hp).2
    have habs : L/2 ≤ |a p| := by
      rw [show |a p| = min L |r p| from abs_clamp_eq_min hL0.le _]
      exact le_min (by linarith) hr'.le
    have hh := pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) habs 2
    rw [sq_abs, show (L/2)^2 = L^2/4 by ring] at hh
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
  have hmass' : 4*L*intervalMean X (fun n => if ∃ p ∈ B, p ∣ n then 1 else 0) ≤
      (16/L)*primeVariance X a := by
    have hb : intervalMean X (fun n => if ∃ p ∈ B, p ∣ n then 1 else 0) ≤ primeMass B := hmass
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ L^2/4 by positivity)
    rw [show 16/L*primeVariance X a = (16*primeVariance X a)/L by ring]
    exact (le_div_iff₀ hL0).2 (by nlinarith only [hh, hbig])
  have hpair := intervalMean_prime_pairs (X := X) T
    (fun p hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2)
  have hpair' := mul_le_mul_of_nonneg_left hpair (show 0 ≤ 20*L^2 by positivity)
  linarith only [hbound, hmass', hpair']

private theorem scaled_slope_small (f : ℕ → ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ b > 0, ∀ᶠ X : ℕ in atTop, ∀ s c : ℝ, 0 ≤ s → s ≤ b →
      cappedCost f X s c < 1/2 → |s*c| ≤ D := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (2/D))
  have hk' : 2/D < Real.log (k : ℝ) := by
    rw [← Real.log_exp (2/D)]
    exact Real.log_lt_log (Real.exp_pos _) hk
  let S := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
  have hm : 1/2 ≤ primeMass S := one_half_le_sum_primes_ge_one_div k
  have hS p (hp : p ∈ S) : p.Prime ∧ k ≤ p := by
    have h := mem_sdiff.mp hp
    have hprime := (Nat.mem_primesBelow.mp h.1).2
    exact ⟨hprime, le_of_not_gt fun hlt => h.2 (Nat.mem_primesBelow.mpr ⟨hlt, hprime⟩)⟩
  let R := 1 + ∑ p ∈ S, |f p|
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨1/R, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (S.sup id)] with X hX
  intro s c hs hb hcost
  by_contra! hd
  have hsub : S ⊆ Nat.primesLE X := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(le_sup (f := id) hp).trans hX, (hS p hp).1⟩
  have hterm p (hp : p ∈ S) : 1 ≤ |s*residual f c p| := by
    have hsf : |s*f p| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs]
      have he : |f p| ≤ R := (single_le_sum (fun q (_ : q ∈ S) => abs_nonneg (f q)) hp).trans
        (le_add_of_nonneg_left zero_le_one)
      exact ((mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by field_simp)
    have hlog : 2/D ≤ Real.log (p : ℝ) := hk'.le.trans
      (Real.log_le_log (by linarith [Real.exp_pos (2/D)]) (by exact_mod_cast (hS p hp).2))
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS p hp).1.one_lt.le)
    have ht : 2 ≤ |s*c| * Real.log (p : ℝ) := by
      have hh := mul_le_mul hd.le hlog (by positivity : 0 ≤ 2/D) (abs_nonneg (s*c))
      have hh' : D*(2/D) = 2 := by field_simp
      linarith only [hh, hh']
    have he := abs_sub (s*f p) (s*residual f c p)
    rw [show s*f p - s*residual f c p = (s*c)*Real.log (p : ℝ) by
      unfold residual; ring, abs_mul, abs_of_nonneg hlog0] at he
    linarith only [he, ht, hsf]
  have hle : primeMass S ≤ cappedCost f X s c := by
    unfold primeMass cappedCost
    refine (sum_le_sum (fun p hp => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg p)))
    have hh := pow_le_pow_left₀ zero_le_one (hterm p hp) 2
    rw [one_pow, sq_abs] at hh
    rw [min_eq_right hh]
  linarith only [hm, hle, hcost]

set_option maxHeartbeats 1000000 in
private theorem intervalMean_power_error {f : ℕ → ℝ} (hf : CoprimeAdditive f)
    {L τ δ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ b > 0, ∀ᶠ X : ℕ in atTop, ∀ s d m : ℝ, 0 ≤ s → s ≤ b → |d| ≤ b →
      let r n := s*f n - d*Real.log (n : ℝ)
      intervalMean X (fun n => (clamp L (r n - m) -
        clamp L (truncatedAdditive X r n - m))^2) ≤ τ^2 + 8*L^2*δ := by
  have hz : ∃ M, ∀ X, cappedCost (fun _ => 0) X 1 0 ≤ M := ⟨0, fun X => by
    simp [cappedCost, residual]⟩
  obtain ⟨P, hP⟩ := prime_series_tail hz hδ
  let S := Nat.primesLE P
  have hS p (hp : p ∈ S) : p.Prime := (Nat.mem_primesLE.mp hp).2
  obtain ⟨E, hE, htail⟩ := choose_power_cutoff S hS hδ
  let weight (p k : ℕ) :=
    |f (p^k)| + |Real.log ((p^k : ℕ) : ℝ)| + |f p| + |Real.log (p : ℝ)|
  let M := ∑ p ∈ S, ∑ k ∈ range E, weight p k
  let b := τ/(1+M)
  have hw p k : 0 ≤ weight p k := by dsimp [weight]; positivity
  have hM : 0 ≤ M := sum_nonneg fun p _ => sum_nonneg fun k _ => hw p k
  have hb : 0 < b := by dsimp [b]; positivity
  have hbM : b*M ≤ τ := by
    have he : b*(1+M) = τ := by dsimp only [b]; field_simp
    linarith only [hb, he]
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 P)] with X hX
  intro s d m hs hs' hd
  dsimp only
  let r n := s*f n - d*Real.log (n : ℝ)
  let T := (Nat.primesLE X).filter fun p => P < p
  let e₁ n : ℝ := if ∃ p ∈ S, p^E ∣ n then 1 else 0
  let e₂ n : ℝ := if ∃ p ∈ T, p^2 ∣ n then 1 else 0
  have hSsub : S ⊆ Nat.primesLE X := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans ((le_max_right _ _).trans hX), hS p hp⟩
  have hr : CoprimeAdditive r := by
    intro a b ha hb hab
    dsimp only [r]
    rw [hf a b ha hb hab, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  have hrabs n : |r n| ≤ b*(|f n| + |Real.log (n : ℝ)|) := by
    have hh := abs_sub (s*f n) (d*Real.log (n : ℝ))
    rw [abs_mul, abs_mul, abs_of_nonneg hs] at hh
    dsimp only [r]
    rw [mul_add]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hs' (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
  have hpoint n (hn : n ∈ Icc 1 X) :
      (clamp L (r n - m) - clamp L (truncatedAdditive X r n - m))^2 ≤
        τ^2 + 4*L^2*(e₁ n + e₂ n) := by
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hlarge :
        (clamp L (r n - m) - clamp L (truncatedAdditive X r n - m))^2 ≤ 4*L^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (clamp_sub_abs hL (r n-m)
        (truncatedAdditive X r n-m)) 2
      rw [sq_abs] at hh
      nlinarith only [hh]
    by_cases hsmall : ∃ p ∈ S, p^E ∣ n
    · dsimp only [e₁, e₂]
      rw [ite_eq_left hsmall]
      split_ifs <;> nlinarith only [hlarge, sq_nonneg τ, sq_nonneg L]
    by_cases hbig : ∃ p ∈ T, p^2 ∣ n
    · dsimp only [e₁, e₂]
      rw [ite_eq_right hsmall, ite_eq_left hbig]
      nlinarith only [hlarge, sq_nonneg τ]
    let w p := r (p ^ n.factorization p) - (if p ∣ n then r p else 0)
    have hpr : ∀ p ∈ Nat.primesLE X, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
    have heq : r n - truncatedAdditive X r n = ∑ p ∈ S, w p := by
      rw [additive_sum_primesLE hr hn0 (mem_Icc.mp hn).2, truncatedAdditive,
        additiveOn_eq_sum_dvd hpr r hn0, sum_filter, ← sum_sub_distrib]
      symm
      apply sum_subset hSsub
      intro p hp hp'
      have hprime := hpr p hp
      have hPp : P < p := lt_of_not_ge fun he => hp' (Nat.mem_primesLE.mpr ⟨he, hprime⟩)
      have hpow : ¬ p^2 ∣ n := fun he => hbig ⟨p, mem_filter.mpr ⟨hp, hPp⟩, he⟩
      have hl : n.factorization p ≤ 1 := Nat.le_of_lt_succ (cappedValuation_lt hprime hpow)
      have hdvd := hprime.dvd_iff_one_le_factorization hn0.ne'
      by_cases hpn : p ∣ n
      · have hval := le_antisymm hl (hdvd.mp hpn)
        simp [w, hpn, hval]
      · have hval : n.factorization p = 0 := by
          have hnot := mt hdvd.mpr hpn
          omega
        simp [w, hpn, hval, additive_one hr]
    have hsum : |∑ p ∈ S, w p| ≤ τ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine ((sum_le_sum fun p hp => ?_).trans_eq (mul_sum S _ _).symm).trans hbM
      have hval : n.factorization p < E := cappedValuation_lt (hS p hp)
        (fun he => hsmall ⟨p, hp, he⟩)
      have ht : |w p| ≤ b * weight p (n.factorization p) := by
        have hi : |(if p ∣ n then r p else 0)| ≤ |r p| := by
          split_ifs <;> simp [abs_nonneg]
        have hh := (abs_sub (r (p ^ n.factorization p)) (if p ∣ n then r p else 0)).trans
          (add_le_add_right hi _)
        have he := hh.trans (add_le_add (hrabs _) (hrabs _))
        dsimp only [weight]
        dsimp only [w]
        linarith only [he]
      exact ht.trans (mul_le_mul_of_nonneg_left
        (single_le_sum (fun k (_ : k ∈ range E) => hw p k) (mem_range.mpr hval)) hb.le)
    have hs : |clamp L (r n-m) - clamp L (truncatedAdditive X r n-m)| ≤ τ :=
      (clamp_lipschitz L (r n-m) (truncatedAdditive X r n-m)).trans (by
        rw [show (r n-m)-(truncatedAdditive X r n-m) = r n-truncatedAdditive X r n by ring, heq]
        exact hsum)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hh
    simpa only [e₁, e₂, ite_eq_right hsmall, ite_eq_right hbig, add_zero, mul_zero] using hh
  have hp := intervalMean_mono hpoint
  rw [intervalMean_add, intervalMean_mul, intervalMean_add] at hp
  have he₁ := intervalMean_any_dvd_le X S (fun p => p^E) (fun p hp => pow_pos (hS p hp).pos _)
  have he₂ := intervalMean_any_dvd_le X T (fun p => p^2) (fun p hp =>
    pow_pos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos _)
  have ht := hP T (fun p hp => ⟨(mem_filter.mp hp).2, (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩)
  simp only [zero_pow (by decide : 2 ≠ 0), min_eq_left zero_le_one, zero_div, zero_add] at ht
  have he₁' : intervalMean X e₁ ≤ δ := by push_cast at he₁; exact he₁.trans htail.le
  have he₂' : intervalMean X e₂ ≤ δ := by push_cast at he₂; exact he₂.trans ht.le
  have hconst : intervalMean X (fun _ => τ^2) = τ^2 := by
    have hX0 : (X : ℝ) ≠ 0 := by
      exact_mod_cast (show X ≠ 0 from Nat.ne_of_gt ((le_max_left _ _).trans hX))
    simp only [intervalMean, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  rw [hconst] at hp
  have hh := mul_le_mul_of_nonneg_left (add_le_add he₁' he₂') (show 0 ≤ 4*L^2 by positivity)
  linarith only [hp, hh]

private theorem clipped_projection {X : ℕ} (hX : 2 ≤ X) {L : ℝ} (hL : 2 ≤ L)
    {S : Finset ℕ} (hS : S ⊆ Nat.primesLE X) (r : ℕ → ℝ)
    (hr : ∀ p ∈ S, |r p| ≤ 1)
    (horth : (∑ p ∈ S, r p * Real.log (p : ℝ) / (p : ℝ)) = 0) :
    |RuzsaLowerBound.logProj X (fun p => clamp L (r p))| ≤
      L * primeMass (Nat.primesLE X \ S) := by
  let a p := clamp L (r p)
  let T := Nat.primesLE X \ S
  have hL0 : 0 ≤ L := by linarith
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast
    (show 1 < X by omega))
  have heq : (∑ p ∈ S, a p * Real.log (p : ℝ) / (p : ℝ)) = 0 := by
    refine (sum_congr rfl fun p hp => ?_).trans horth
    rw [show a p = r p from clamp_of_abs_le ((hr p hp).trans (by linarith))]
  change |(1/Real.log (X : ℝ)) * ∑ p ∈ Nat.primesLE X,
    a p * Real.log (p : ℝ) / (p : ℝ)| ≤ L * primeMass T
  rw [← sum_sdiff hS, heq, add_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/Real.log (X : ℝ))]
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ hlog).2
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ T, (L * Real.log (X : ℝ)) * (1 / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have ⟨hpX, hprime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      have hpp : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
      have hlog' := Real.log_le_log (by linarith : (0 : ℝ) < p)
        (by exact_mod_cast hpX : (p : ℝ) ≤ X)
      rw [abs_div, abs_mul, abs_of_nonneg (Real.log_nonneg hpp),
        abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (clamp_abs hL0 _) hlog' (Real.log_nonneg hpp) hL0) (Nat.cast_nonneg p)
    _ = _ := by rw [← mul_sum, primeMass]; ring

private theorem clipped_variance {X : ℕ} {L : ℝ} (hL : 2 ≤ L)
    {S : Finset ℕ} (hS : S ⊆ Nat.primesLE X)
    (r : ℕ → ℝ) (hsmall : ∀ p ∈ S, |r p| ≤ 1)
    (hlarge : ∀ p ∈ Nat.primesLE X \ S, 1 ≤ |r p|) :
    let W := ∑ p ∈ Nat.primesLE X, min ((r p)^2) 1 / (p : ℝ)
    let V := primeVariance X (fun p => clamp L (r p))
    primeVarianceOn S r + primeMass (Nat.primesLE X \ S) = W ∧ W ≤ V ∧ V ≤ L^2*W := by
  let T := Nat.primesLE X \ S
  let a p := clamp L (r p)
  have hL0 : 0 ≤ L := by linarith
  have hL2 : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L-2)]
  have hSterm p (hp : p ∈ S) : min ((r p)^2) 1 = (r p)^2 := by
    apply min_eq_left
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hsmall p hp) 2
  have hTterm p (hp : p ∈ T) : min ((r p)^2) 1 = 1 := by
    apply min_eq_right
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one (hlarge p hp) 2
  have hSclamp p (hp : p ∈ S) : a p = r p := clamp_of_abs_le ((hsmall p hp).trans (by linarith))
  have hTclamp p (hp : p ∈ T) : 1 ≤ (a p)^2 ∧ (a p)^2 ≤ L^2 := by
    have hupper := pow_le_pow_left₀ (abs_nonneg _) (clamp_abs hL0 (r p)) 2
    rw [sq_abs] at hupper
    refine ⟨?_, hupper⟩
    have hlow : 1 ≤ |a p| := by
      rw [show |a p| = min L |r p| from abs_clamp_eq_min hL0 _]
      exact le_min (by linarith) (hlarge p hp)
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one hlow 2
  dsimp only
  unfold primeVariance primeVarianceOn primeMass
  rw [← sum_sdiff hS (f := fun p => min ((r p)^2) 1 / (p:ℝ))]
  have hgood : (∑ p ∈ S, min ((r p)^2) 1 / (p:ℝ)) =
      ∑ p ∈ S, (r p)^2 / (p:ℝ) := sum_congr rfl fun p hp => by rw [hSterm p hp]
  have hbad : (∑ p ∈ T, min ((r p)^2) 1 / (p:ℝ)) =
      ∑ p ∈ T, 1 / (p:ℝ) := sum_congr rfl fun p hp => by rw [hTterm p hp]
  rw [hgood, hbad, ← sum_sdiff hS (f := fun p => (a p)^2 / (p:ℝ))]
  have hclamp : (∑ p ∈ S, (a p)^2 / (p:ℝ)) =
      ∑ p ∈ S, (r p)^2 / (p:ℝ) := sum_congr rfl fun p hp => by rw [hSclamp p hp]
  rw [hclamp]
  refine ⟨add_comm _ _, add_le_add_left (sum_le_sum fun p hp =>
    div_le_div_of_nonneg_right (hTclamp p hp).1 (Nat.cast_nonneg p)) _, ?_⟩
  rw [mul_add]
  apply add_le_add
  · rw [mul_sum]
    exact sum_le_sum fun p hp => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hTclamp p hp).2 (Nat.cast_nonneg p)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hL2
      (show 0 ≤ ∑ p ∈ S, (r p)^2 / (p:ℝ) by positivity)

private theorem intervalMean_const {X : ℕ} (hX : 0 < X) (c : ℝ) :
    intervalMean X (fun _ => c) = c := by
  have hX' : (X : ℝ) ≠ 0 := by positivity
  simp only [intervalMean, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp

private theorem intervalMean_sq_triangle (X : ℕ) (u v w : ℕ → ℝ) :
    intervalMean X (fun n => (u n - w n)^2) ≤
      2*intervalMean X (fun n => (u n - v n)^2) + 2*intervalMean X (fun n => (v n - w n)^2) := by
  rw [← intervalMean_mul, ← intervalMean_mul, ← intervalMean_add]
  apply intervalMean_mono
  intro n _
  nlinarith only [sq_add_bound (u n-v n) (v n-w n)]

set_option maxHeartbeats 3000000 in
theorem exists_convergent_prime_series {f : ℕ → ℝ} (hf : CoprimeAdditive f)
    (hdesc : HasDensity (descents f) 0) :
    ∃ c M : ℝ, ∀ X : ℕ, cappedCost f X 1 c ≤ M := by
  by_contra hdiv
  obtain ⟨C4, hC4, hfourth⟩ := Moments.elliott_fourth_moment
  obtain ⟨c₀, C₀, hc₀, hC₀, hlower⟩ := RuzsaLowerBound.ruzsa_variance_lower_bound
  let κ := min c₀ 1 / 1000
  have hκ : 0 < κ := div_pos (lt_min hc₀ zero_lt_one) (by norm_num)
  have hκ₁ : κ ≤ 1 := by
    dsimp only [κ]
    linarith only [min_le_right c₀ (1 : ℝ)]
  have hκ₀ : 1000*κ ≤ c₀ := by
    dsimp only [κ]
    linarith only [min_le_left c₀ (1 : ℝ)]
  let D := 8*(2*C4+2)
  let L := max 2 ((20*D+16)/κ)
  have hL : 2 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := by linarith
  have hLD : 20*D+16 ≤ L*κ := (div_le_iff₀ hκ).mp (le_max_right _ _)
  let μ := min (1/4) (κ/((20+C₀)*L^2))
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  have hμ' : μ ≤ 1/4 := min_le_left _ _
  have hμ₁ : μ ≤ 1 := by linarith
  have hμL : (20+C₀)*L^2*μ ≤ κ := by
    have hh := (le_div_iff₀ (show 0 < (20+C₀)*L^2 by positivity)).mp
      (min_le_right (1/4 : ℝ) (κ/((20+C₀)*L^2)))
    change μ*((20+C₀)*L^2) ≤ κ at hh
    simpa only [mul_comm] using hh
  have hμL₁ : L^2*μ ≤ 1 := by
    nlinarith only [hμL, hκ₁, show 0 ≤ C₀*L^2*μ by positivity, show 0 ≤ L^2*μ by positivity]
  have hμL₂ : 20*L^2*μ ≤ κ := by
    nlinarith only [hμL, show 0 ≤ C₀*L^2*μ by positivity]
  have hμL₃ : C₀*L^2*μ ≤ κ := by
    nlinarith only [hμL, show 0 ≤ 20*L^2*μ by positivity]
  let ε := κ*μ
  have hε : 0 < ε := mul_pos hκ hμ
  have hε₁ : ε ≤ 1 := (mul_le_mul hκ₁ hμ₁ hμ.le zero_le_one).trans_eq (by norm_num)
  let δ := ε/(8*L^2)
  have hδ : 0 < δ := by positivity
  obtain ⟨b₀, hb₀, hpower⟩ := intervalMean_power_error hf hL₀.le hε hδ
  obtain ⟨b₁, hb₁, hslope⟩ := scaled_slope_small f hb₀
  let b := min b₀ b₁
  have hb : 0 < b := lt_min hb₀ hb₁
  obtain ⟨H, _, hH, hshort⟩ := weak_mangerel_short_interval (V := 1) hL₀.le hε 1
  have hH' : 0 < (H : ℝ) := by positivity
  let η := ε/(8*L*H)
  have hη : 0 < η := by positivity
  let W := C4*(1+L^2)+μ
  have hboundary : ∀ᶠ X : ℕ in atTop, (2*(H:ℝ)/X)*W < ε^2 := by
    have ht : Tendsto (fun X : ℕ => (2*(H:ℝ)/X)*W) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)).mul_const W
    exact ht.eventually (eventually_lt_nhds (sq_pos_of_pos hε))
  have hev := (eventually_ge_atTop (2 : ℕ)).and
    ((cappedCost_eventual_gt hdiv hb (show μ < 1/2 by linarith)).and
    (hpower.and (hslope.and ((hfourth (K := 1) zero_le_one hμ).and
    ((hfourth hL₀.le hμ).and ((hlower hL₀.le hε).and
    (hshort.and ((clamp_variation_eventually hdesc hL₀.le hb₀.le hη).and hboundary))))))))
  obtain ⟨X, hX, hfit, hpow, hslo, hfour₁, hfourL, hlo, hsh, hvar, hbd⟩ := hev.exists
  have hX₀ : 0 < X := by omega
  obtain ⟨s, hs, S, hS, c, hcost, hmem, hrS, horth⟩ := exists_capped_fit hμ hfit hb
  let P := Nat.primesLE X
  let T := P \ S
  let d := s*c
  let r n := s * residual f c n
  let a n := clamp L (r n)
  let m := primeMean X a
  let v := primeVariance X a
  let u n := truncatedAdditive X a n - m
  let F n := clamp L (r n - m)
  let G n := clamp L (truncatedAdditive X r n - m)
  let a₁ p := if p ∈ S then r p else 0
  let v₁ := primeVarianceOn S r
  let m₁ := primeMeanOn S r
  have hs₀ : 0 < s := hs.1
  have hs₁ : s < b := hs.2
  have hr n : r n = s*f n-d*Real.log (n : ℝ) := by dsimp [r, d, residual]; ring
  have hd : |d| ≤ b₀ := hslo s c hs₀.le (hs₁.le.trans (min_le_right _ _))
    (hcost ▸ (show μ < 1/2 by linarith))
  have hT p (hp : p ∈ T) : 1 ≤ |r p| := le_of_not_gt fun h =>
    (mem_sdiff.mp hp).2 (hmem p (mem_sdiff.mp hp).1 h)
  have hlogorth : (∑ p ∈ S, r p * Real.log (p : ℝ) / (p : ℝ)) = 0 := by
    calc
      _ = s * ∑ p ∈ S, residual f c p * Real.log (p : ℝ) / (p : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        dsimp only [r]
        ring
      _ = 0 := by rw [horth, mul_zero]
  have ⟨hcost', hvlo, hvhi⟩ := clipped_variance hL hS r hrS hT
  change (∑ p ∈ P, min ((r p)^2) 1 / (p : ℝ)) = μ at hcost
  rw [hcost] at hcost' hvlo hvhi
  change v₁ + primeMass T = μ at hcost'
  change μ ≤ v at hvlo
  change v ≤ L^2*μ at hvhi
  have hv₀ : 0 < v := hμ.trans_le hvlo
  have hv₁ : v ≤ 1 := hvhi.trans hμL₁
  have hmass : primeMass T ≤ μ := by linarith only [hcost', primeVarianceOn_nonneg S r]
  have hvgood : v₁ ≤ μ := by linarith only [hcost', primeMass_nonneg T]
  have ha p (_ : p ∈ P) : |a p| ≤ L := clamp_abs hL₀.le _
  have ha₁ p (_ : p ∈ P) : |a₁ p| ≤ 1 := by
    by_cases hp' : p ∈ S
    · simpa only [a₁, ite_eq_left hp'] using hrS p hp'
    · simp [a₁, hp']
  have hm : m = m₁ + primeMeanOn T a := by
    unfold m primeMean primeMeanOn
    rw [← sum_sdiff hS, add_comm]
    congr 1
    exact sum_congr rfl fun p hp => by
      rw [show a p = r p from clamp_of_abs_le ((hrS p hp).trans (by linarith))]
  have hmabs : |m₁-m| ≤ L*μ := by
    rw [hm, show m₁-(m₁+primeMeanOn T a) = -primeMeanOn T a by ring, abs_neg]
    exact (LargePrimes.mean_abs T a (fun p _ => clamp_abs hL₀.le _)).trans
      (mul_le_mul_of_nonneg_left hmass hL₀.le)
  have hmsq := pow_le_pow_left₀ (abs_nonneg _) hmabs 2
  rw [sq_abs, mul_pow] at hmsq
  have hmsq' : (m₁-m)^2 ≤ μ := by
    nlinarith only [hmsq, mul_le_mul_of_nonneg_right hμL₁ hμ.le]
  have hm4 : (m₁-m)^4 ≤ μ := by
    have hh := pow_le_pow_left₀ (sq_nonneg (m₁-m)) hmsq' 2
    have he := mul_le_mul_of_nonneg_right hμ₁ hμ.le
    nlinarith only [hh, he]
  have hgood4 := hfour₁ a₁ ha₁
  simp only [a₁, truncated_mask X S r hS, mean_mask r hS, variance_mask r hS] at hgood4
  change intervalMean X (fun n => (additiveOn S r n-m₁)^4) ≤ C4*(v₁^2+1^2*v₁)+μ at hgood4
  have hvgsq : v₁^2 ≤ μ := by
    have h₀ := primeVarianceOn_nonneg S r
    have h₁ := pow_le_pow_left₀ h₀ hvgood 2
    nlinarith only [h₁, mul_le_mul_of_nonneg_right hμ₁ hμ.le]
  have hgood4' : intervalMean X (fun n => (additiveOn S r n-m)^4) ≤ D*μ := by
    have hpoint n (_ : n ∈ Icc 1 X) :
        (additiveOn S r n-m)^4 ≤ 8*((additiveOn S r n-m₁)^4+(m₁-m)^4) := by
      have hh := Moments.quartic_add (additiveOn S r n-m₁) (m₁-m)
      rwa [show additiveOn S r n-m₁+(m₁-m) = additiveOn S r n-m by ring] at hh
    have hmean := intervalMean_mono hpoint
    rw [intervalMean_mul, intervalMean_add, intervalMean_const hX₀] at hmean
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hvgsq hvgood) hC4.le
    dsimp only [D]
    norm_num at hgood4
    nlinarith only [hmean, hgood4, hmul, hm4]
  have hclamp := intervalMean_clamp_error hL hS r hrS
  change intervalMean X (fun n => (G n-u n)^2) ≤ (20/L)*
    intervalMean X (fun n => (additiveOn S r n-m)^4) + (16/L)*v + 20*L^2*(primeMass T)^2 at hclamp
  have hclamp' : intervalMean X (fun n => (G n-u n)^2) ≤ 2*κ*v := by
    have h₁ := mul_le_mul_of_nonneg_left hgood4' (show 0 ≤ 20/L by positivity)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have h₂ := mul_le_mul_of_nonneg_left hvlo (show 0 ≤ (20/L)*D by positivity)
    have h₃ : (20/L)*D+(16/L) ≤ κ := by
      rw [show (20/L)*D+(16/L) = (20*D+16)/L by ring]
      exact (div_le_iff₀ hL₀).2 (by simpa only [mul_comm] using hLD)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hv₀.le
    have h₅ := pow_le_pow_left₀ (primeMass_nonneg T) hmass 2
    have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 20*L^2 by positivity)
    have h₇ := mul_le_mul_of_nonneg_right hμL₂ hμ.le
    have h₈ := mul_le_mul_of_nonneg_left hvlo hκ.le
    nlinarith only [hclamp, h₁, h₂, h₄, h₆, h₇, h₈]
  have hpow' := hpow s d m hs₀.le (hs₁.le.trans (min_le_left _ _)) hd
  simp_rw [← hr] at hpow'
  change intervalMean X (fun n => (F n-G n)^2) ≤ ε^2 + 8*L^2*δ at hpow'
  have hpow'' : intervalMean X (fun n => (F n-G n)^2) ≤ 2*ε := by
    have h₁ := mul_le_mul_of_nonneg_right hε₁ hε.le
    have h₂ : 8*L^2*δ = ε := by dsimp only [δ]; field_simp
    nlinarith only [h₁, h₂, hpow']
  have herror : intervalMean X (fun n => (F n-u n)^2) ≤ 8*κ*v := by
    have hh := intervalMean_sq_triangle X F G u
    have he := mul_le_mul_of_nonneg_left hvlo hκ.le
    dsimp only [ε] at hpow''
    linarith only [hh, hpow'', hclamp', he]
  have hF n j : |F (n+j)-F n| ≤ 2*L := clamp_sub_abs hL₀.le _ _
  have ht := hvar s d m hs₀.le hd
  simp_rw [← hr] at ht
  change intervalMean X (fun n => |F (n+1)-F n|) < η at ht
  let I := Icc H (X-H)
  have hI : I ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hH.trans_le h₁, h₂.trans (Nat.sub_le _ _)⟩
  have hcmp := short_comparison (X := X) hH I (fun n hn => by
    obtain ⟨hnH, hnX⟩ := mem_Icc.mp hn
    exact ⟨hnH, by omega⟩) hL₀.le hF m
    (z := truncatedAdditive X a)
  have ht' := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 8*L*H by positivity)
  have hη' : 8*L*H*η = ε := by dsimp only [η]; field_simp
  rw [hη'] at ht'
  have hsh' := hsh a ha hv₁
  have hinterior : (1/(X:ℝ))*∑ n ∈ I, (u n)^2 ≤ 64*κ*v + 5*ε := by
    change (1/(X:ℝ))*∑ n ∈ I, (u n)^2 ≤ 8*intervalMean X (fun n => (F n-u n)^2) +
      8*L*H*intervalMean X (fun n => |F (n+1)-F n|) +
      4*((1/(X:ℝ))*∑ n ∈ Icc H X, (shortAverage H (truncatedAdditive X a) n-m)^2) at hcmp
    linarith only [hcmp, herror, ht', hsh']
  have hw := hfourL a ha
  change intervalMean X (fun n => (u n)^4) ≤ C4*(v^2+L^2*v)+μ at hw
  have hw' : intervalMean X (fun n => (u n)^4) ≤ W := by
    have hh := pow_le_pow_left₀ hv₀.le hv₁ 2
    have he := mul_le_mul_of_nonneg_left hv₁ (sq_nonneg L)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hh he) hC4.le
    dsimp only [W]
    linarith only [hw, hsum]
  have hB := boundary_fourth hX₀ hH u
  dsimp only at hB
  have hB' : (1/(X:ℝ))*∑ n ∈ Icc 1 X \ I, (u n)^2 < ε := by
    by_contra! he
    have hh := pow_le_pow_left₀ hε.le he 2
    have hb := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 2*(H:ℝ)/X by positivity)
    exact (not_lt_of_ge (hh.trans (hB.trans hb))) hbd
  have hupper : intervalMean X (fun n => (u n)^2) ≤ 64*κ*v + 6*ε := by
    rw [intervalMean, ← sum_sdiff hI, mul_add]
    linarith only [hinterior, hB']
  have hproj := clipped_projection hX hL hS r hrS hlogorth
  have hproj' := pow_le_pow_left₀ (abs_nonneg _) (hproj.trans
    (mul_le_mul_of_nonneg_left hmass hL₀.le)) 2
  rw [sq_abs, mul_pow] at hproj'
  have hproj'' := mul_le_mul_of_nonneg_left hproj' hC₀.le
  have hproj''' := mul_le_mul_of_nonneg_right hμL₃ hμ.le
  have hlow := hlo a ha
  change c₀*v - C₀*(RuzsaLowerBound.logProj X a)^2 - ε ≤
    intervalMean X (fun n => (u n)^2) at hlow
  have hεv := mul_le_mul_of_nonneg_left hvlo hκ.le
  have hc := mul_le_mul_of_nonneg_right hκ₀ hv₀.le
  dsimp only [ε] at hlow hupper
  nlinarith only [hlow, hupper, hproj'', hproj''', hεv, hc, mul_pos hκ hv₀]

end P1122

theorem Conjectures.Erdos.P1122 : (
open scoped Classical in
letI := Classical.propDecidable;
open scoped Topology in
let HasDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun x : ℕ => (((Finset.range x).filter (· ∈ A)).card : ℝ) / x) Filter.atTop (𝓝 d);
open Filter in
open scoped Topology in
∀ f : ℕ → ℝ,
    (∀ (a b : ℕ), 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b) →
    HasDensity {n | 1 ≤ n ∧ f (n + 1) < f n} 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n
) := by
  dsimp only
  intro f hf hdesc
  obtain ⟨c, M, hM⟩ := P1122.exists_convergent_prime_series hf hdesc
  exact ⟨c, P1122.eq_const_mul_log_of_convergent hf hdesc ⟨M, hM⟩⟩
