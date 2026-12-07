import Mathlib

-- Clean-room formalization of the counterexample to Erdos Problem 301
-- based on the mathematical proof by Donald Della Pietra (2026).

/- Independent formalization following the mathematical argument of
Donald Della Pietra (2026), A positive-density improvement for all-length
unit-fraction-free sets. -/

namespace P301

def Admissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ B ⊆ A.erase a, (1 : ℚ) / a ≠ ∑ b ∈ B, (1 : ℚ) / b

def Rough (L n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → L ≤ p

theorem Rough.of_dvd {L n m : ℕ} (hn : Rough L n) (hm : m ∣ n) : Rough L m :=
  fun p hp hpm ↦ hn p hp (dvd_trans hpm hm)

theorem Rough.odd {L n : ℕ} (hn : Rough L n) (hL : 2 < L) : Odd n := by
  by_contra h
  have := hn 2 Nat.prime_two (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))
  omega

theorem two_le_card_of_relation {A B : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (hB : B ⊆ A.erase a) (h : (1 : ℚ) / a = ∑ b ∈ B, (1 : ℚ) / b) :
    2 ≤ B.card := by
  by_contra! hlt
  rcases (show B.card = 0 ∨ B.card = 1 by omega) with h0 | h1
  · have := Finset.card_eq_zero.mp h0
    subst B
    simp [ha.ne'] at h
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    have hne := (Finset.mem_erase.mp (hB (Finset.mem_singleton_self b))).1
    simp only [Finset.sum_singleton, one_div, inv_inj, Nat.cast_inj] at h
    exact hne h.symm

theorem admissible_iff {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    Admissible A ↔ ∀ a ∈ A, ∀ B ⊆ A.erase a, 2 ≤ B.card →
      (1 : ℚ) / a ≠ ∑ b ∈ B, (1 : ℚ) / b := by
  exact ⟨fun h a ha B hB _ ↦ h a ha B hB, fun h a ha B hB he ↦
    h a ha B hB (two_le_card_of_relation (hpos a ha) hB he) he⟩

theorem head_scale {a N : ℕ} {B : Finset ℕ} (ha : 0 < a)
    (hB : ∀ b ∈ B, b ∈ Finset.Icc 1 N) (hk : 2 ≤ B.card)
    (he : (1 : ℚ) / a = ∑ b ∈ B, (1 : ℚ) / b) : a * B.card < N := by
  obtain ⟨b, hb, hbN⟩ : ∃ b ∈ B, b < N := by
    by_contra! hn
    have hs : B ⊆ {N} := by
      intro b hb
      exact Finset.mem_singleton.mpr (le_antisymm (Finset.mem_Icc.mp (hB _ hb)).2 (hn _ hb))
    have := Finset.card_le_card hs
    simp at this
    omega
  have hn : 0 < (N : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt hbN)
  have hlt : (∑ _i ∈ B, (1 : ℚ) / N) < ∑ i ∈ B, (1 : ℚ) / i := by
    apply Finset.sum_lt_sum
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hB i hi)
      exact one_div_le_one_div_of_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    · refine ⟨b, hb, one_div_lt_one_div_of_lt ?_ (by exact_mod_cast hbN)⟩
      exact_mod_cast (Finset.mem_Icc.mp (hB b hb)).1
  rw [← he] at hlt
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hlt
  have := (div_lt_div_iff₀ hn (show 0 < (a : ℚ) by exact_mod_cast ha)).mp hlt
  exact_mod_cast (by linarith : (a : ℚ) * B.card < N)

theorem exact_coordinates {a b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (h : b*c = a*(b+c)) :
    ∃ t r s : ℕ, 0 < t ∧ 0 < r ∧ r < s ∧ r.Coprime s ∧
      a = t*r*s ∧ b = t*r*(r+s) ∧ c = t*s*(r+s) := by
  let g := b.gcd c
  let r := b / g
  let s := c / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hb
  have hbr : g*r = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
  have hcs : g*s = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
  have hr : 0 < r := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hbr; omega
  have hrs : r < s := by simpa only [← hbr, ← hcs, Nat.mul_lt_mul_left hg] using hbc
  have hc : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hred : g*(r*s) = a*(r+s) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * (g * (r*s)) = b*c := by rw [← hbr, ← hcs]; ring
         _ = a*(b+c) := h
         _ = g*(a*(r+s)) := by rw [← hbr, ← hcs]; ring
  have hcop : (r+s).Coprime (r*s) :=
    (Nat.coprime_self_add_left.mpr hc.symm).mul_right (Nat.coprime_add_self_left.mpr hc)
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right
    (show r+s ∣ g*(r*s) by rw [hred]; exact dvd_mul_left ..)
  have htpos : 0 < t := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn, hg.ne'] at ht
  refine ⟨t,r,s,htpos,hr,hrs,hc,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (show 0 < r+s by omega)
    calc a*(r+s) = g*(r*s) := hred.symm
         _ = t*r*s*(r+s) := by rw [ht]; ring
  · rw [← hbr, ht]; ring
  · rw [← hcs, ht]; ring

theorem recover_coordinates {b c t r s : ℕ} (hr : r.Coprime s)
    (hb : b = t*r*(r+s)) (hc : c = t*s*(r+s)) (ht : 0 < t) (hrp : 0 < r) :
    r = b / b.gcd c ∧ s = c / b.gcd c ∧ t = b.gcd c / (r+s) := by
  have hb' : b = (t*(r+s))*r := by rw [hb]; ring
  have hc' : c = (t*(r+s))*s := by rw [hc]; ring
  have hg : b.gcd c = t*(r+s) := by rw [hb', hc', Nat.gcd_mul_left, hr.gcd_eq_one, mul_one]
  have hsum : 0 < r+s := by omega
  rw [hg, hb', hc']
  simp [Nat.mul_div_cancel_left _ (Nat.mul_pos ht hsum), Nat.mul_div_cancel _ hsum]

theorem two_term_product {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1 : ℚ)/a = 1/b + 1/c ↔ b*c = a*(b+c) := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · intro h
    field_simp at h
    exact_mod_cast (by linarith : (b : ℚ)*c = a*(b+c))
  · intro h
    have h' : (b : ℚ)*c = a*(b+c) := by exact_mod_cast h
    field_simp
    linarith

theorem localize {N : ℕ} {H T B : Finset ℕ} {a : ℕ}
    (hH : ∀ n ∈ H, N < 3*n ∧ 2*n < N ∧ Odd n)
    (hT : ∀ n ∈ T, N ≤ 2*n ∧ n ≤ N)
    (ha : a ∈ H ∪ T) (hB : B ⊆ (H ∪ T).erase a)
    (he : (1 : ℚ) / a = ∑ b ∈ B, (1 : ℚ) / b) (hN : 0 < N) :
    ∃ b c : ℕ, B = {b,c} ∧ b < c ∧ a ∈ H ∧ b ∈ T ∧ c ∈ T ∧
      Even b ∧ Even c ∧ b*c = a*(b+c) := by
  have range' : ∀ n ∈ H ∪ T, 0 < n ∧ N < 3*n ∧ n ≤ N := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · obtain ⟨_,_,_⟩ := hH n hn
      omega
    · obtain ⟨_,_⟩ := hT n hn
      omega
  have hsub (b) (hb : b ∈ B) := (Finset.mem_erase.mp (hB hb)).2
  obtain ⟨ha0, ha3, _⟩ := range' _ ha
  have h2 := two_le_card_of_relation ha0 hB he
  have hs := head_scale ha0 (fun b hb ↦ Finset.mem_Icc.mpr
    ⟨(range' _ (hsub b hb)).1, (range' _ (hsub b hb)).2.2⟩) h2 he
  have hk : B.card = 2 := by
    by_contra hn
    have := Nat.mul_le_mul_left a (show 3 ≤ B.card by omega)
    omega
  rw [hk] at hs
  have haH : a ∈ H := (Finset.mem_union.mp ha).resolve_right (fun h ↦ by
    have := (hT _ h).1; omega)
  obtain ⟨u,v,huv,hpair⟩ := Finset.card_eq_two.mp hk
  obtain ⟨b,c,hbc,hB'⟩ : ∃ b c, b < c ∧ B = {b,c} := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u,v,h,hpair⟩
    · exact ⟨v,u,h,by rw [hpair, Finset.pair_comm]⟩
  have hb := hsub b (by simp [hB'])
  have hc := hsub c (by simp [hB'])
  have hprod := (two_term_product ha0 (range' _ hb).1 (range' _ hc).1).mp
    (by simpa [hB', hbc.ne] using he)
  obtain ⟨t,r,s,_,_,_,_,ha',hb',hc'⟩ := exact_coordinates (range' _ hb).1 hbc hprod
  have hodd := (hH a haH).2.2
  rw [ha', Nat.odd_mul, Nat.odd_mul] at hodd
  have hev := hodd.1.2.add_odd hodd.2
  have heb : Even b := hb' ▸ hev.mul_left _
  have hec : Even c := hc' ▸ hev.mul_left _
  have top (n) (hn : n ∈ H ∪ T) (en : Even n) : n ∈ T :=
    (Finset.mem_union.mp hn).resolve_left (fun h ↦ (Nat.not_odd_iff_even.mpr en) (hH _ h).2.2)
  exact ⟨b,c,hB',hbc,haH,top b hb heb,top c hc hec,heb,hec,hprod⟩

theorem narrow_coordinates {a c t r s : ℕ}
    (ha : a = t*r*s) (hc : c = t*s*(r+s)) (h3 : c < 3*a) : s < 2*r := by
  apply Nat.lt_of_mul_lt_mul_left (a := t*s)
  rw [hc, ha] at h3
  nlinarith only [h3]

end P301

namespace P301

open Finset
open scoped ArithmeticFunction.vonMangoldt

noncomputable def primeWeight (w : ℕ → ℝ) : ℕ →*₀ ℝ where
  toFun n := if n=0 then 0 else (n.primeFactorsList.map w).prod
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a=0
    · simp [ha]
    by_cases hb : b=0
    · simp [hb]
    simp [ha,hb, ((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]

theorem primeWeight_prime (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : primeWeight w p = w p := by
  simp [primeWeight, hp.ne_zero, Nat.primeFactorsList_prime hp]

theorem primeWeight_nonneg {w : ℕ → ℝ} (hw : ∀ p, p.Prime → 0 ≤ w p) (n : ℕ) :
    0 ≤ primeWeight w n := by
  by_cases hn : n=0
  · simp [hn]
  simp only [primeWeight, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn, ↓reduceIte]
  apply List.prod_nonneg
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ p hp rfl
  exact hw p (Nat.prime_of_mem_primeFactorsList hp)

theorem weighted_log_sum (g : ℕ →*₀ ℝ) (Y : ℕ) :
    ∑ n ∈ Ioc 0 Y, g n * Real.log n =
      ∑ m ∈ Ioc 0 Y, g m * ∑ d ∈ Ioc 0 (Y/m), g d * Λ d := by
  let f : ArithmeticFunction ℝ := ⟨g,g.map_zero⟩
  let l : ArithmeticFunction ℝ := ⟨fun n ↦ g n * Λ n, by simp⟩
  change _ = ∑ m ∈ Ioc 0 Y, f m * ∑ d ∈ Ioc 0 (Y/m), l d
  rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f l Y]
  apply sum_congr rfl
  intro n _
  rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b ↦ f a * l b)]
  apply sum_congr rfl
  intro d hd
  change g n * Λ d = g (n / d) * (g d * Λ d)
  rw [← mul_assoc, ← map_mul, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]

theorem weighted_mangoldt (g : ℕ →*₀ ℝ) (hg : ∀ n, 0 ≤ g n) {z : ℝ} (hz : 0 ≤ z)
    (hz' : z < 2) (hp : ∀ p, p.Prime → g p ≤ z) (Y : ℕ) :
    (∑ d ∈ Ioc 0 Y, g d * Λ d) ≤
      (2*(Real.log 4+4)/(1-z/2)) * Y := by
  let C := Real.log 4+4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K := ⌊Real.log Y / Real.log 2⌋₊
  have hh := Chebyshev.sum_PrimePow_eq_sum_sum (fun n ↦ g n * Λ n)
    (x := (Y:ℝ)) (by positivity)
  rw [Nat.floor_natCast] at hh
  have hfull : (∑ d ∈ Ioc 0 Y, g d * Λ d) =
      ∑ d ∈ Ioc 0 Y with IsPrimePow d, g d * Λ d := by
    symm
    apply sum_filter_of_ne
    intro d hd h
    by_contra hn
    exact h (by simp [ArithmeticFunction.vonMangoldt_apply,hn])
  rw [hfull, hh]
  have block (k) (hk : k ∈ Icc 1 K) :
      (∑ p ∈ Ioc 0 ⌊(Y:ℝ)^(1/(k:ℝ))⌋₊ with p.Prime, g (p^k) * Λ (p^k)) ≤
      (2*C*Y)*(z/2)^k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by
      have := (mem_Icc.mp hk).1; omega)
    let U := (Y:ℝ)/2^i
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hsub : (Ioc 0 ⌊(Y:ℝ)^(1/((i+1:ℕ):ℝ))⌋₊).filter Nat.Prime ⊆
        (Ioc 0 ⌊U⌋₊).filter Nat.Prime := by
      intro p h
      obtain ⟨⟨h0,hp'⟩,hpr⟩ := mem_filter.mp h |>.imp_left mem_Ioc.mp
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨h0,Nat.le_floor ?_⟩,hpr⟩
      have hpow : (p:ℝ)^(i+1) ≤ Y := by
        have hreal := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).mp hp'
        rwa [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
          Real.rpow_natCast] at hreal
      have hpi := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ))
        (show (2:ℝ) ≤ p by exact_mod_cast hpr.two_le) i
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2^i)).mpr
      calc (p:ℝ)*2^i ≤ p*(p:ℝ)^i := by gcongr
           _ ≤ _ := by simpa [pow_succ, mul_comm] using hpow
    calc
      _ ≤ ∑ p ∈ (Ioc 0 ⌊(Y:ℝ)^(1/((i+1:ℕ):ℝ))⌋₊).filter Nat.Prime,
           z^(i+1) * Real.log p := by
        apply sum_le_sum
        intro p h
        have hpr := (mem_filter.mp h).2
        rw [map_pow, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero i),
          ArithmeticFunction.vonMangoldt_apply_prime hpr]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg p) (hp p hpr) _)
          (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      _ ≤ ∑ p ∈ (Ioc 0 ⌊U⌋₊).filter Nat.Prime, z^(i+1)*Real.log p := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p h _
        exact mul_nonneg (pow_nonneg hz _) (Real.log_nonneg (by exact_mod_cast
          (mem_filter.mp h).2.one_le))
      _ = z^(i+1) * Chebyshev.theta U := (mul_sum ..).symm
      _ ≤ z^(i+1) * (C*U) := by
        gcongr
        exact (Chebyshev.theta_le_psi U).trans (Chebyshev.psi_le_const_mul_self hU)
      _ = _ := by dsimp [U]; rw [div_pow, pow_succ (2:ℝ)]; ring
  calc
    _ ≤ ∑ k ∈ Icc 1 K, (2*C*Y)*(z/2)^k := sum_le_sum block
    _ ≤ ∑ k ∈ range (K+1), (2*C*Y)*(z/2)^k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k h; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
      · intros; positivity
    _ = (2*C*Y)* ∑ k ∈ range (K+1), (z/2)^k := (mul_sum ..).symm
    _ ≤ (2*C*Y) * (1-z/2)⁻¹ := by
      gcongr
      exact sum_le_hasSum _ (fun n _ ↦ pow_nonneg (by positivity) n)
        (hasSum_geometric_of_lt_one (by positivity : 0 ≤ z/2) (by linarith))
    _ = _ := by dsimp [C]; ring

theorem log_mean_bound (g : ℕ →*₀ ℝ) (hg : ∀ n, 0 ≤ g n) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z < 2) (hp : ∀ p, p.Prime → g p ≤ z) (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y, g n) * Real.log Y ≤
      (2*(Real.log 4+4)/(1-z/2)+1) * Y * ∑ n ∈ Ioc 0 Y, g n / n := by
  let C := 2*(Real.log 4+4)/(1-z/2)
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg (by positivity) (by linarith)
  have hlog : (∑ n ∈ Ioc 0 Y, g n * Real.log n) ≤
      C*Y * ∑ n ∈ Ioc 0 Y, g n / n := by
    rw [weighted_log_sum, mul_sum]
    apply sum_le_sum
    intro m hm
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).1
    have hdiv : ((Y/m:ℕ):ℝ) ≤ (Y:ℝ)/m := by
      apply (le_div_iff₀ hm0).mpr
      exact_mod_cast Nat.div_mul_le_self Y m
    calc _ ≤ g m * (C * (Y/m:ℕ)) :=
           mul_le_mul_of_nonneg_left (weighted_mangoldt g hg hz hz' hp _) (hg m)
         _ ≤ g m * (C*((Y:ℝ)/m)) := by gcongr; exact hg m
         _ = _ := by ring
  have hrem : (∑ n ∈ Ioc 0 Y, g n * (Real.log Y - Real.log n)) ≤
      (Y:ℝ) * ∑ n ∈ Ioc 0 Y, g n / n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hn0,hnY⟩ := mem_Ioc.mp hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hY : (Y:ℝ) ≠ 0 := by exact_mod_cast (hn0.trans_le hnY).ne'
    rw [← Real.log_div hY hn']
    calc _ ≤ g n * ((Y:ℝ)/n) := mul_le_mul_of_nonneg_left
           (le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)) (hg n)
         _ = _ := by ring
  rw [sum_mul]
  have h := add_le_add hlog hrem
  rw [← sum_add_distrib] at h
  simp_rw [← mul_add, add_sub_cancel] at h
  dsimp [C] at h
  linarith

theorem euler_majorant (f : ℕ →* ℝ) (hf : ∀ n, 0 ≤ f n)
    (hp : ∀ p, p.Prime → f p < 1) (Y : ℕ) :
    ∑ n ∈ Ioc 0 Y, f n ≤ ∏ p ∈ (Y+1).primesBelow, (1-f p)⁻¹ := by
  classical
  let e : {x // x ∈ Ioc 0 Y} ↪ (Y+1).smoothNumbers :=
    ⟨fun x ↦ ⟨x.1, Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp x.2).1
      (Nat.lt_succ_of_le (mem_Ioc.mp x.2).2)⟩, fun x y h ↦
        Subtype.ext (congrArg (fun a : (Y+1).smoothNumbers ↦ a.val) h)⟩
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} h ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf _)]; exact hp p h) (Y+1)).2
  calc
    _ = ∑ x ∈ (Ioc 0 Y).attach.map e, f (x:ℕ) := by
      rw [sum_map]
      exact (sum_attach (Ioc 0 Y) f).symm
    _ ≤ _ := sum_le_hasSum _ (fun x _ ↦ hf x) hh

noncomputable def harmonicWeight (g : ℕ →*₀ ℝ) : ℕ →* ℝ where
  toFun n := g n / n
  map_one' := by simp
  map_mul' a b := by simp [div_mul_div_comm]

theorem one_variable_mean (g : ℕ →*₀ ℝ) (hg : ∀ n, 0 ≤ g n) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z < 2) (hp : ∀ p, p.Prime → g p ≤ z) {Y : ℕ} (hY : 2 ≤ Y) :
    (∑ n ∈ Ioc 0 Y, g n) ≤
      (2*(Real.log 4+4)/(1-z/2)+1) * Y / Real.log Y *
        ∏ p ∈ (Y+1).primesBelow, (1-g p/p)⁻¹ := by
  have he := euler_majorant (harmonicWeight g) (fun n ↦ div_nonneg (hg _) (by positivity))
    (fun p hpr ↦ (div_lt_one (by exact_mod_cast hpr.pos : (0:ℝ)<p)).mpr
      ((hp _ hpr).trans_lt (hz'.trans_le (by exact_mod_cast hpr.two_le)))) Y
  change ∑ n ∈ Ioc 0 Y, g n/n ≤ ∏ p ∈ (Y+1).primesBelow, (1-g p/p)⁻¹ at he
  have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hC : 0 ≤ (2*(Real.log 4+4)/(1-z/2)+1) * Y :=
    mul_nonneg (add_nonneg (div_nonneg (by positivity) (by linarith)) zero_le_one) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  exact (log_mean_bound g hg hz hz' hp Y).trans (mul_le_mul_of_nonneg_left he hC)

theorem prime_log_sum {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ p ∈ (Y+1).primesBelow, Real.log p/p ≤ 2 * Real.log Y := by
  have he := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ Y
  simp only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] at he
  have hs : ∑ p ∈ (Y+1).primesBelow, Real.log p/p ≤ ∑ n ∈ Ioc 0 Y, Λ n/n := by
    calc _ = ∑ p ∈ (Y+1).primesBelow, Λ p/p := sum_congr rfl fun p hp ↦ by
            rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesBelow hp)]
         _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro p hp
              exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesBelow hp).pos,
                Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hp)⟩
            · intros; positivity
  apply hs.trans
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  apply le_of_mul_le_mul_left (a := (Y:ℝ)) _ hY'
  rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ Ioc 0 Y, 2*(Λ n * (Y/n:ℕ)) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn0,hnY⟩ := mem_Ioc.mp hn
      have h1 : 1 ≤ Y/n := (Nat.le_div_iff_mul_le hn0).mpr (by simpa)
      have hrem := Nat.mod_lt Y hn0
      have hde := Nat.div_add_mod Y n
      have h2 : Y ≤ 2*(Y/n)*n := by nlinarith only [hde,hrem,Nat.mul_le_mul_right n h1]
      have hn' : (0:ℝ)<n := by exact_mod_cast hn0
      rw [← mul_div_assoc, div_le_iff₀ hn']
      have hh := mul_le_mul_of_nonneg_right (show (Y:ℝ) ≤ 2*((Y/n:ℕ):ℝ)*n by exact_mod_cast h2)
        (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
      linarith only [hh]
    _ = 2* ∑ n ∈ Ioc 0 Y, Real.log n := by rw [he, mul_sum]
    _ ≤ _ := by
      have hh := Real.sum_log_le' (x := (Y:ℝ)) (by exact_mod_cast hY)
      rw [Nat.floor_natCast] at hh
      linarith

noncomputable def dirichletWeight (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^s
  map_one' := by simp
  map_mul' a b := by simp [Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

theorem shifted_product_bound (Y : ℕ) {h : ℝ} (hh : 0 < h) :
    ∏ p ∈ (Y+1).primesBelow, (1 - (p:ℝ)^(-1-h))⁻¹ ≤ 1 + 1/h := by
  let f := dirichletWeight (-1-h)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith : -1-h < -1)
  change (∏ p ∈ (Y+1).primesBelow, (1 - f p)⁻¹) ≤ _
  rw [EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hf]
  apply (Summable.tsum_le_tsum_of_inj (fun n : (Y+1).smoothNumbers ↦ n.val) Subtype.val_injective
    (fun n _ ↦ (show 0 ≤ f n from Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun _ ↦ le_rfl) (hf.subtype _) hf).trans
  apply hf.tsum_le_of_sum_range_le
  intro n
  have hf0 : f 0 = 0 := Real.zero_rpow (by linarith)
  have hf1 : f 1 = 1 := f.map_one
  cases n with
  | zero => simp; positivity
  | succ n =>
    cases n with
    | zero => simp [hf0]; positivity
    | succ n =>
      rw [sum_range_succ', hf0, add_zero, sum_range_succ', hf1]
      have hanti : AntitoneOn (fun x : ℝ ↦ x^(-1-h)) (Set.Icc 1 (1+n:ℝ)) :=
        fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
      have hi := AntitoneOn.sum_le_integral (a:=n) hanti
      rw [integral_rpow (Or.inr ⟨by linarith, by
          rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ 1+n)]
          simp⟩), Real.one_rpow, show -1-h+1 = -h by ring] at hi
      have hpow := Real.rpow_nonneg (show 0 ≤ (1:ℝ)+n by positivity) (-h)
      have hi' : ((1+(n:ℝ))^(-h)-1)/(-h) ≤ 1/h := by
        rw [div_neg, ← neg_div, div_le_div_iff_of_pos_right hh]; linarith
      change (∑ i ∈ range n, ((i+1+1:ℕ):ℝ)^(-1-h)) + 1 ≤ _
      have hsum := hi.trans hi'
      push_cast at *
      simpa [add_comm, add_left_comm, add_assoc] using (add_le_add_left hsum 1)

noncomputable def eulerMass (Y : ℕ) : ℝ :=
  ∏ p ∈ (Y+1).primesBelow, (1-(p:ℝ)⁻¹)⁻¹

theorem eulerMass_lower (Y : ℕ) : Real.log (Y+1) ≤ eulerMass Y := by
  let f : ℕ →* ℝ := { toFun n := (n:ℝ)⁻¹, map_one' := by simp,
                       map_mul' a b := by simp [mul_comm] }
  have he := euler_majorant f (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (fun p hp ↦ (inv_lt_one₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
      (by exact_mod_cast hp.one_lt)) Y
  change (∑ n ∈ Ioc 0 Y, (n:ℝ)⁻¹) ≤ eulerMass Y at he
  apply le_trans _ he
  have h := log_add_one_le_harmonic Y
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  have heq : Icc 1 Y = Ioc 0 Y := by ext p; simp; omega
  simpa [heq] using h

theorem eulerMass_upper {Y : ℕ} (hY : 2 ≤ Y) : eulerMass Y ≤ 243 * Real.log Y := by
  let h := (Real.log Y)⁻¹
  have hY' : (1:ℝ)<Y := by exact_mod_cast (show 1<Y by omega)
  have hl := Real.log_pos hY'
  have hh : 0<h := inv_pos.mpr hl
  have primefac (p : ℕ) (hp : p.Prime) :
      (1-(p:ℝ)⁻¹)⁻¹ ≤ (1-(p:ℝ)^(-1-h))⁻¹ * Real.exp (2*h*(Real.log p/p)) := by
    have hp' : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    have pp : (0:ℝ)<p := by linarith
    let u := (p:ℝ)⁻¹
    let v := (p:ℝ)^(-1-h)
    have hu : u ≤ 1/2 := by dsimp [u]; simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hp'
    have huu : 0 < u := inv_pos.mpr pp
    have hv : v = u * Real.exp (-(h*Real.log p)) := by
      dsimp [v,u]
      rw [sub_eq_add_neg, Real.rpow_add pp, Real.rpow_neg_one, Real.rpow_def_of_pos pp]
      congr 2; ring
    have hzp : 0 ≤ h*Real.log p := mul_nonneg hh.le (Real.log_nonneg (by linarith))
    have hvu : v ≤ u := by
      rw [hv]; exact mul_le_of_le_one_right huu.le (Real.exp_le_one_iff.mpr (by linarith))
    have hd : 0 < 1-u := by linarith
    have hd' : 0 < 1-v := by linarith
    have hdiff : u-v ≤ u*(h*Real.log p) := by
      rw [hv]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(h*Real.log p))) huu.le]
    change (1-u)⁻¹ ≤ (1-v)⁻¹ * _
    rw [inv_mul_eq_div, le_div_iff₀ hd', inv_mul_eq_div]
    apply (le_trans _ (Real.add_one_le_exp _))
    apply (div_le_iff₀ hd).mpr
    change 1-v ≤ (2*h*(Real.log p/p)+1)*(1-u)
    rw [div_eq_mul_inv]
    change 1-v ≤ (2*h*(Real.log p*u)+1)*(1-u)
    nlinarith only [hdiff, mul_nonneg (mul_nonneg huu.le hzp) (show 0≤1-2*u by linarith)]
  have hp := prod_le_prod₀ (s := (Y+1).primesBelow)
    (fun p hp ↦ inv_nonneg.mpr (sub_nonneg.mpr ((inv_lt_one₀ (by exact_mod_cast
      (Nat.prime_of_mem_primesBelow hp).pos : (0:ℝ)<p)).mpr (by exact_mod_cast
        (Nat.prime_of_mem_primesBelow hp).one_lt)).le))
    (fun p hp ↦ primefac p (Nat.prime_of_mem_primesBelow hp))
  unfold eulerMass
  apply hp.trans
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  have hs := prime_log_sum (show 1≤Y by omega)
  have hs' : 2*h* (∑ p ∈ (Y+1).primesBelow, Real.log p/p) ≤ 4 := by
    calc _ ≤ 2*h*(2*Real.log Y) := mul_le_mul_of_nonneg_left hs (by positivity)
         _ = 4 := by dsimp [h]; field_simp; norm_num
  have hprod := shifted_product_bound Y hh
  have bound : Real.exp 4 ≤ 81 := by
    have h3 := Real.exp_one_lt_d9
    calc _ = (Real.exp 1)^4 := by rw [← Real.exp_nat_mul]; norm_num
         _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
         _ = _ := by norm_num
  calc _ ≤ (1 + 1/h)*Real.exp (2*h* ∑ p ∈ (Y+1).primesBelow, Real.log p/p) :=
         mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
       _ ≤ (1+1/h)*81 := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hs').trans bound)
         (by positivity)
       _ ≤ _ := by
         simp [h]
         have := (Real.log_le_log (by norm_num) (show (2:ℝ)≤Y by exact_mod_cast hY))
         linarith [Real.log_two_gt_d9]

theorem inv_sq_sum (S : Finset ℕ) : ∑ p ∈ S, (p:ℝ)⁻¹^2 ≤ 2 := by
  have telesc (n : ℕ) : (∑ p ∈ range (n+2), (p:ℝ)⁻¹^2) ≤ 2 - 1/(n+1) := by
    induction n with
    | zero => norm_num [sum_range_succ]
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      have h (x : ℝ) (hx : 0 < x) : (x+1)⁻¹^2 ≤ 1/x - 1/(x+1) := by
        have hx' : 0 < x+1 := by positivity
        field_simp
        nlinarith
      have hh := h (n+1) (by positivity)
      rw [show (n:ℝ)+1+1 = n+2 by ring] at hh ⊢
      linarith
  apply le_trans _ ((telesc (S.sup id)).trans (sub_le_self _ (by positivity)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
  intro p hp
  have hh : p ≤ S.sup id := le_sup (f:=id) hp
  exact mem_range.mpr (by omega)

noncomputable def localMass (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

theorem localMass_pos {p : ℕ} (hp : p.Prime) : 0 < localMass p :=
  inv_pos.mpr (sub_pos.mpr ((inv_lt_one₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
    (by exact_mod_cast hp.one_lt)))

noncomputable def potential (Y : ℕ) := Real.log (eulerMass Y)

theorem potential_sum (Y : ℕ) : potential Y = ∑ p ∈ (Y+1).primesBelow, Real.log (localMass p) :=
  Real.log_prod (fun _ hp ↦ (localMass_pos (Nat.prime_of_mem_primesBelow hp)).ne')

theorem potential_mono : Monotone potential := by
  intro a b hab
  rw [potential_sum,potential_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesBelow.mpr ((Nat.mem_primesBelow.mp hp).imp_left (fun h ↦ by omega))
  · intro p hp _
    apply Real.log_nonneg
    apply (one_le_inv₀ (by exact (inv_pos.mp (localMass_pos (Nat.prime_of_mem_primesBelow hp))))).mpr
    exact sub_le_self _ (by positivity)

theorem log_factor_upper {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3/2) :
    -Real.log (1-a/p) ≤ a*Real.log (localMass p) + 9*((p:ℝ)⁻¹)^2 := by
  let u := (p:ℝ)⁻¹
  have hu0 : 0<u := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hu : u ≤ 1/2 := by
    dsimp [u]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : 0<(2:ℝ))
      (show (2:ℝ)≤p by exact_mod_cast hp.two_le)
  have hau : a*u ≤ 3/4 := by nlinarith only [mul_le_mul ha' hu hu0.le (by norm_num : 0≤(3/2:ℝ))]
  have hl := Real.one_sub_inv_le_log_of_pos (show 0<1-a*u by linarith)
  have hupper : (1-a*u)⁻¹ ≤ 1+a*u+4*(a*u)^2 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0<1-a*u)]
    nlinarith only [mul_nonneg (sq_nonneg (a*u)) (sub_nonneg.mpr hau)]
  have hbase := Real.log_le_sub_one_of_pos (show 0<1-u by linarith)
  have hsq := mul_le_mul_of_nonneg_right (mul_self_le_mul_self ha ha') (sq_nonneg u)
  rw [localMass,Real.log_inv,div_eq_mul_inv]
  change -Real.log (1-a*u) ≤ a*(-Real.log (1-u)) + 9*u^2
  nlinarith only [hl,hupper,mul_le_mul_of_nonneg_left hbase ha,hsq]

theorem weighted_euler_upper (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (a : ℕ → ℝ)
    (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 3/2) :
    (∏ p ∈ P, (1-a p/p)⁻¹) ≤ Real.exp (18 + ∑ p ∈ P, a p*Real.log (localMass p)) := by
  have h0 (p) (h : p ∈ P) : 0 < 1-a p/p := by
    have hpp : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have hh := (ha p h).2
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr (by linarith))
  rw [← Real.log_le_log_iff (prod_pos (fun p h ↦ inv_pos.mpr (h0 p h))) (Real.exp_pos _),
    Real.log_exp,Real.log_prod (fun p h ↦ (inv_pos.mpr (h0 p h)).ne')]
  simp only [Real.log_inv]
  have h := sum_le_sum fun p h ↦ log_factor_upper (hp p h) (ha p h).1 (ha p h).2
  rw [sum_add_distrib,← mul_sum] at h
  linarith [inv_sq_sum P]

noncomputable def layer (L x : ℕ) (small z : ℝ) (p : ℕ) : ℝ :=
  if p ≤ L then small else if p ≤ x then z else 1

theorem layer_sum (L x Y : ℕ) (hLx : L ≤ x) (small z : ℝ) :
    (∑ p ∈ (Y+1).primesBelow, layer L x small z p * Real.log (localMass p)) =
      potential Y + (z-1)*potential (min x Y) + (small-z)*potential (min L Y) := by
  have cut (u) : ((Y+1).primesBelow.filter (fun p ↦ p≤u)) = (min u Y+1).primesBelow := by
    ext p
    simp only [mem_filter,Nat.mem_primesBelow,Nat.lt_succ_iff,le_min_iff]
    tauto
  have expand (p : ℕ) :
      layer L x small z p * Real.log (localMass p) =
      Real.log (localMass p) + (z-1)*(if p≤x then Real.log (localMass p) else 0) +
      (small-z)*(if p≤L then Real.log (localMass p) else 0) := by
    unfold layer
    split_ifs <;> first | omega | ring
  simp only [expand,sum_add_distrib,← mul_sum,← sum_filter,cut,← potential_sum]

theorem layer_mean {L x Y : ℕ} (hLx : L ≤ x) (hY : 2 ≤ Y) {small z : ℝ}
    (hsmall : small ∈ Set.Icc 0 (3/2)) (hz : z ∈ Set.Icc 0 (3/2)) :
    (∑ n ∈ Ioc 0 Y, primeWeight (layer L x small z) n) ≤
      ((2*(Real.log 4+4)/(1-(3/2)/2)+1)*243*Real.exp 18) * Y *
      Real.exp ((z-1)*potential (min x Y) + (small-z)*potential (min L Y)) := by
  let w := layer L x small z
  have bound (p) : w p ∈ Set.Icc 0 (3/2) := by
    dsimp [w,layer]
    split_ifs <;> first | assumption | exact ⟨by norm_num,by norm_num⟩
  have g := one_variable_mean (primeWeight w) (primeWeight_nonneg (fun p _ ↦ (bound p).1))
    (z := 3/2) (by norm_num) (by norm_num)
    (fun p h ↦ by rw [primeWeight_prime w h]; exact (bound p).2) hY
  have exp_eq : (∏ p ∈ (Y+1).primesBelow, (1-primeWeight w p/p)⁻¹) =
      ∏ p ∈ (Y+1).primesBelow, (1-w p/p)⁻¹ :=
    prod_congr rfl (fun p h ↦ by rw [primeWeight_prime w (Nat.prime_of_mem_primesBelow h)])
  have he := weighted_euler_upper (Y+1).primesBelow (fun _ hp ↦ Nat.prime_of_mem_primesBelow hp) w (fun p _ ↦ bound p)
  have assoc' (u v : ℝ) : 18+(potential Y+u+v)=(18+potential Y)+(u+v) := by ring
  have unpot : Real.exp (potential Y) = eulerMass Y := Real.exp_log
    (prod_pos (s := (Y+1).primesBelow) (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp)))
  rw [show w = layer L x small z by rfl, layer_sum L x Y hLx, assoc',
    Real.exp_add, Real.exp_add 18, unpot] at he
  rw [exp_eq] at g
  have hlog := Real.log_pos (show (1:ℝ)<Y by exact_mod_cast (show 1<Y by omega))
  apply g.trans
  calc _ ≤ (2*(Real.log 4+4)/(1-(3/2)/2)+1)*Y/Real.log Y *
            (Real.exp 18*eulerMass Y*Real.exp ((z-1)*potential (min x Y)+(small-z)*potential (min L Y))) :=
           mul_le_mul_of_nonneg_left he (by norm_num; positivity)
       _ ≤ (2*(Real.log 4+4)/(1-(3/2)/2)+1)*Y/Real.log Y *
            (Real.exp 18*(243*Real.log Y)*Real.exp ((z-1)*potential (min x Y)+(small-z)*potential (min L Y))) := by
           gcongr
           exact eulerMass_upper hY
       _ = _ := by field_simp

def omegaBand (L x n : ℕ) := n.primeFactorsList.countP (fun p ↦ decide (L<p ∧ p≤x))

theorem omegaBand_mono {L n : ℕ} : Monotone (fun x ↦ omegaBand L x n) := by
  intro x y h
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  exact fun p _ hp ↦ ⟨hp.1,hp.2.trans h⟩

theorem omegaBand_cap {n Y : ℕ} (hn : n≤Y) (L x : ℕ) :
    omegaBand L (min x Y) n = omegaBand L x n := by
  apply List.countP_congr
  simp only [decide_eq_true_eq,le_min_iff]
  intro p hp
  have := (Nat.le_of_mem_primeFactorsList hp).trans hn
  tauto

theorem omegaBand_mul {r s : ℕ} (hr : r≠0) (hs : s≠0) (L x : ℕ) :
    omegaBand L x (r*s) = omegaBand L x r + omegaBand L x s := by
  simp only [omegaBand,(Nat.perm_primeFactorsList_mul hr hs).countP_eq,List.countP_append]

def Source (L : ℕ) (small : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactorsList, p ≤ L → small = 1

theorem layer_on_source {n : ℕ} (hn : n≠0) {L x : ℕ} {small z : ℝ} (h : Source L small n) :
    primeWeight (layer L x small z) n = z^(omegaBand L x n) := by
  change (if n=0 then 0 else _) = _
  simp only [hn,↓reduceIte,omegaBand]
  revert h
  change (∀ p ∈ n.primeFactorsList, p≤L → small=1) → _
  generalize n.primeFactorsList = l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro hs
    have hh := ih (fun q hq ↦ hs q (by simp [hq]))
    by_cases h₁ : p≤L
    · have hsmall := hs p (by simp) h₁
      subst small
      simp [layer,h₁,not_lt.mpr h₁,hh]
    · by_cases h₂ : p≤x <;> simp [layer,h₁,h₂,Nat.lt_of_not_ge h₁,hh,pow_succ,mul_comm]

def Centered (L : ℕ) (A K : ℝ) (n : ℕ) : Prop :=
  ∀ x ≥ L, (omegaBand L x n : ℝ) ≤ A*(potential x - potential L)+K

noncomputable def irregular (Y L : ℕ) (small A K : ℝ) : Finset ℕ := by
  classical exact (Ioc 0 Y).filter fun n ↦ Source L small n ∧ ¬ Centered L A K n

noncomputable def meanConstant : ℝ := (2*(Real.log 4+4)/(1-(3/2)/2)+1)*243*Real.exp 18

theorem meanConstant_pos : 0 < meanConstant := by unfold meanConstant; norm_num; positivity

theorem centered_tail {Y L : ℕ} (hLY : L≤Y) (hY : 2≤Y) {small A K z : ℝ}
    (hb : small ∈ Set.Icc 0 (3/2)) (hA : 0≤A) (hz : 1<z) (hz' : z≤3/2)
    (htail : z-1 < A*Real.log z) :
    ((irregular Y L small A K).card : ℝ) ≤
      meanConstant * Y * Real.exp ((small-1)*potential L - K*Real.log z + (z-1)) *
        (1-Real.exp ((z-1)-A*Real.log z))⁻¹ := by
  classical
  let H (j : ℕ) := (Icc L Y).filter (fun x ↦ potential x - potential L ≤ j+1)
  have hinh (j : ℕ) : (H j).Nonempty := ⟨L,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hLY⟩,by simp; positivity⟩⟩
  let u (j) := (H j).max' (hinh j)
  have hu (j) : L≤u j ∧ u j≤Y ∧ potential (u j)-potential L ≤ j+1 := by
    obtain ⟨hx,h⟩ := mem_filter.mp ((H j).max'_mem (hinh j))
    exact ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,h⟩
  let bad (j : ℕ) := (Ioc 0 Y).filter fun n ↦ Source L small n ∧ A*j+K < (omegaBand L (u j) n : ℝ)
  let J := ⌊potential Y - potential L⌋₊+1
  have covers : irregular Y L small A K ⊆ (range J).biUnion bad := by
    intro n hn
    obtain ⟨hn,hsrc,hirr⟩ := mem_filter.mp hn
    unfold Centered at hirr
    push Not at hirr
    obtain ⟨x,hx,hbad⟩ := hirr
    let t := min x Y
    have ht : L ≤ t := le_min hx hLY
    have hnon : 0 ≤ potential t-potential L := sub_nonneg.mpr (potential_mono ht)
    let j := ⌊potential t-potential L⌋₊
    have hj : (j:ℝ) ≤ potential t-potential L := Nat.floor_le hnon
    have hupper := Nat.lt_floor_add_one (potential t-potential L)
    have htu : t ≤ u j := (H j).le_max' t (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,min_le_right ..⟩,hupper.le⟩)
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (sub_le_sub_right
      (potential_mono (min_le_right x Y)) _))), mem_filter.mpr ⟨hn,hsrc,?_⟩⟩
    have hh : (omegaBand L x n : ℝ) ≤ omegaBand L (u j) n := by
      rw [← omegaBand_cap (mem_Ioc.mp hn).2 L x]
      exact_mod_cast omegaBand_mono htu
    have htx := potential_mono (min_le_left x Y)
    change potential t ≤ potential x at htx
    linarith only [hh,hbad,mul_le_mul_of_nonneg_left hj hA,mul_le_mul_of_nonneg_left htx hA]
  let B := meanConstant * Y * Real.exp ((small-1)*potential L-K*Real.log z+(z-1))
  let R := Real.exp ((z-1)-A*Real.log z)
  have bound (j : ℕ) : ((bad j).card : ℝ) ≤ B * R^j := by
    let w := primeWeight (layer L (u j) small z)
    have hw (n : ℕ) : 0 ≤ w n := by
      apply primeWeight_nonneg
      intro p _
      simp only [layer]
      split_ifs <;> first | exact hb.1 | linarith
    have markov : ((bad j).card:ℝ)*Real.exp ((A*j+K)*Real.log z) ≤ ∑ n ∈ Ioc 0 Y, w n := by
      calc _ = ∑ _n ∈ bad j, Real.exp ((A*j+K)*Real.log z) := by simp
           _ ≤ ∑ n ∈ bad j, w n := by
             apply sum_le_sum
             intro n h
             obtain ⟨hn,hs,hj⟩ := mem_filter.mp h
             change _ ≤ primeWeight _ n
             rw [layer_on_source (mem_Ioc.mp hn).1.ne' hs,← Real.rpow_natCast,
               Real.rpow_def_of_pos (by linarith : 0<z),Real.exp_le_exp,mul_comm (Real.log z)]
             exact mul_le_mul_of_nonneg_right hj.le (Real.log_nonneg hz.le)
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ ↦ hw n)
    have hm := layer_mean (hu j).1 hY hb ⟨by linarith,hz'⟩
    rw [min_eq_left (hu j).2.1,min_eq_left hLY] at hm
    have boundexp : (z-1)*potential (u j)+(small-z)*potential L ≤
        (small-1)*potential L+(z-1)*(j+1) := by
      linarith only [mul_le_mul_of_nonneg_left (hu j).2.2 (show 0≤z-1 by linarith)]
    have hp0 : 0 ≤ meanConstant*Y := mul_nonneg meanConstant_pos.le (by positivity)
    have htotal := (markov.trans hm).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr boundexp) hp0)
    apply le_of_mul_le_mul_right (a:=Real.exp ((A*j+K)*Real.log z)) _ (Real.exp_pos _)
    refine htotal.trans (le_of_eq ?_)
    dsimp only [B,R]
    rw [← Real.exp_nat_mul, mul_assoc (meanConstant*Y),mul_assoc (meanConstant*Y),
      ← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  have cardle := (card_le_card covers).trans card_biUnion_le
  calc _ ≤ ∑ j ∈ range J, ((bad j).card : ℝ) := by exact_mod_cast cardle
       _ ≤ ∑ j ∈ range J, B * R^j := sum_le_sum (fun j _ ↦ bound j)
       _ ≤ _ := by
         rw [← mul_sum]
         apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg meanConstant_pos.le (by positivity)) (Real.exp_pos _).le)
         exact sum_le_hasSum _ (fun j _ ↦ pow_nonneg (Real.exp_pos _).le j)
           (hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (sub_neg.mpr htail)))

theorem potential_nonneg (n : ℕ) : 0 ≤ potential n := by
  have h := potential_mono (Nat.zero_le n)
  have he : potential 0 = 0 := by norm_num [potential,eulerMass,Nat.primesBelow,filter_singleton]
  rwa [he] at h

theorem rough_residual {L x Y : ℕ} (hLx : L≤x) (hY : 2≤Y) {γ : ℝ} (hg : 0≤γ) (hg' : γ≤1) :
    (∑ n ∈ Ioc 0 Y, primeWeight (layer L x 0 γ) n) ≤ meanConstant * Y *
      (Real.exp ((γ-1)*potential x-γ*potential L) + Real.exp ((γ-1)*potential Y)) := by
  have h := layer_mean hLx hY (show (0:ℝ) ∈ Set.Icc 0 (3/2) by constructor <;> norm_num)
    (show γ ∈ Set.Icc 0 (3/2) from ⟨hg,by linarith⟩)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg meanConstant_pos.le (by positivity))
  by_cases hx : x≤Y
  · rw [min_eq_left hx,min_eq_left (hLx.trans hx),zero_sub,neg_mul,← sub_eq_add_neg]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [min_eq_right (le_of_not_ge hx),zero_sub,neg_mul]
    apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (by linarith [mul_nonneg hg (potential_nonneg (min L Y))])

end P301

namespace P301

open Finset

variable {ι : Type*}

noncomputable def symTerm (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p

theorem symTerm_zero (s : Finset ι) (w : ι → ℝ) : symTerm s w 0 = 1 := by
  simp [symTerm]

theorem symTerm_insert [DecidableEq ι] {p : ι} {s : Finset ι} (hp : p ∉ s)
    (w : ι → ℝ) (k : ℕ) :
    symTerm (insert p s) w (k+1) = symTerm s w (k+1) + w p * symTerm s w k := by
  classical
  have hex (t : Finset ι) (ht : t ∈ s.powersetCard k) : p ∉ t :=
    fun h ↦ hp ((mem_powersetCard.mp ht).1 h)
  rw [symTerm, powersetCard_succ_insert hp, sum_union, sum_image]
  · unfold symTerm
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    exact fun t ht ↦ prod_insert (hex t ht)
  · intro u hu v hv he
    simpa [hex u hu, hex v hv] using congrArg (fun t : Finset ι ↦ t.erase p) he
  · refine disjoint_left.mpr fun t ht h ↦ ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact hp ((mem_powersetCard.mp ht).1 (mem_insert_self ..))

noncomputable def truncProd (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1 : ℝ)^j * symTerm s w j

theorem truncProd_zero (s : Finset ι) (w : ι → ℝ) : truncProd s w 0 = 1 := by
  simp [truncProd, symTerm_zero]

theorem truncProd_succ (s : Finset ι) (w : ι → ℝ) (k : ℕ) :
    truncProd s w (k+1) = truncProd s w k + (-1 : ℝ)^(k+1) * symTerm s w (k+1) :=
  sum_range_succ ..

theorem truncProd_insert [DecidableEq ι] {p : ι} {s : Finset ι} (hp : p ∉ s)
    (w : ι → ℝ) (k : ℕ) :
    truncProd (insert p s) w (k+1) = truncProd s w (k+1) - w p * truncProd s w k := by
  induction k with
  | zero =>
    simp [truncProd_succ, truncProd_zero, symTerm_insert hp, symTerm_zero]
    ring
  | succ k ih =>
    rw [truncProd_succ (insert p s), ih, symTerm_insert hp, truncProd_succ s w (k+1),
      truncProd_succ s w k, pow_succ (-1 : ℝ) (k+1)]
    ring

theorem bonferroni (s : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ s, w p ∈ Set.Icc 0 1) (k : ℕ) :
    (∏ p ∈ s, (1-w p)) ≤ truncProd s w (2*k) ∧
    truncProd s w (2*k+1) ≤ ∏ p ∈ s, (1-w p) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have he (j : ℕ) : truncProd (∅ : Finset ι) w j = 1 := by
      induction j with
      | zero => exact truncProd_zero .. 
      | succ j ih => simp [truncProd_succ, ih, symTerm,
          powersetCard_eq_empty.mpr (show (∅ : Finset ι).card < j+1 by simp)]
    simp [he]
  | @insert p s hp ih =>
    have hs : ∀ q ∈ s, w q ∈ Set.Icc 0 1 := fun q h ↦ hw q (mem_insert_of_mem h)
    obtain ⟨hp0,hp1⟩ := hw p (mem_insert_self ..)
    rw [prod_insert hp]
    constructor
    · cases k with
      | zero =>
        rw [Nat.mul_zero, truncProd_zero]
        apply (mul_le_of_le_one_left (prod_nonneg fun q h ↦ sub_nonneg.mpr (hs q h).2)
          (show 1-w p ≤ 1 by linarith)).trans
        exact prod_le_one₀ (fun q h ↦ sub_nonneg.mpr (hs q h).2) (fun q h ↦ by have := (hs q h).1; linarith)
      | succ k =>
        rw [show 2*(k+1) = 2*k+1+1 by omega, truncProd_insert hp]
        have h1 := (ih hs (k+1)).1
        rw [show 2*(k+1) = 2*k+1+1 by omega] at h1
        linarith only [h1, mul_le_mul_of_nonneg_left (ih hs k).2 hp0]
    · rw [truncProd_insert hp]
      linarith only [(ih hs k).2, mul_le_mul_of_nonneg_left (ih hs k).1 hp0]

theorem truncation_error (s : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ s, w p ∈ Set.Icc 0 1) (k : ℕ) :
    truncProd s w (2*k) - (∏ p ∈ s, (1-w p)) ≤ symTerm s w (2*k+1) := by
  have hh := (bonferroni s w hw k).2
  rw [truncProd_succ, pow_succ, pow_mul] at hh
  norm_num at hh
  linarith

private theorem binomial_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    a^(k+1) + (k+1 : ℕ)*b*a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    have hn : 0 ≤ ((k:ℝ)+1)*b^2*a^k := by positivity
    push_cast at h ⊢
    simp only [pow_succ] at h ⊢
    nlinarith only [h, hn]

theorem factorial_mul_symTerm_le (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * symTerm s w k ≤ (∑ p ∈ s, w p)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [symTerm_zero]
    | succ k => simp [symTerm, powersetCard_eq_empty.mpr (show (∅ : Finset ι).card < k+1 by simp)]
  | @insert p s hp ih =>
    cases k with
    | zero => simp [symTerm_zero]
    | succ k =>
      have hs : ∀ q ∈ s, 0 ≤ w q := fun q h ↦ hw q (mem_insert_of_mem h)
      have hp0 := hw p (mem_insert_self ..)
      have h₁ := ih hs (k+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih hs k)
        (show 0 ≤ ((k:ℝ)+1)*w p by positivity)
      have h₃ := binomial_lower (sum_nonneg hs) hp0 k
      rw [symTerm_insert hp, sum_insert hp, add_comm (w p)]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₁ ⊢
      push_cast at h₃
      linarith only [h₁,h₂,h₃]

/- Values for the retained weight on the three residue lines and their intersection. -/
noncomputable def lineWeight {p : ℕ} (u v w : ℝ) (r s : ZMod p) : ℝ :=
  if r = 0 then (if s = 0 then 0 else u)
  else if s = 0 then v else if s = -r then w else 1

theorem lineWeight_bounds {p : ℕ} {u v w : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (r s : ZMod p) :
    lineWeight u v w r s ∈ Set.Icc 0 1 := by
  unfold lineWeight
  split_ifs <;> first | assumption | exact ⟨by norm_num, by norm_num⟩

theorem lineWeight_sum (p : ℕ) [NeZero p] (u v w : ℝ) :
    (∑ r : ZMod p, ∑ s : ZMod p, lineWeight u v w r s) =
      (p:ℝ)^2 - (3-u-v-w)*p + (2-u-v-w) := by
  classical
  have row (r : ZMod p) : (∑ s : ZMod p, lineWeight u v w r s) =
      (p - 2 + v+w) + (if r = 0 then (p-1)*u - (p-2+v+w) else 0 : ℝ) := by
    by_cases hr : r = 0
    · subst r
      have h (s : ZMod p) : lineWeight u v w 0 s = u - (if s = 0 then u else 0) := by
        by_cases hs : s = 0 <;> simp [lineWeight,hs]
      simp [h, sum_sub_distrib, sub_mul]
    · have h (s : ZMod p) : lineWeight u v w r s =
          1 + (if s = 0 then v-1 else 0) + (if s = -r then w-1 else 0) := by
        by_cases h0 : s = 0
        · subst s
          simp [lineWeight,hr,Ne.symm (neg_ne_zero.mpr hr)]
        · by_cases hn : s = -r <;> simp [lineWeight,hr,h0,hn]
      simp [h,sum_add_distrib,hr]
      ring
  simp [row,sum_add_distrib]
  ring

theorem small_prime_factor (p : ℕ) [NeZero p] :
    (∑ r : ZMod p, ∑ s : ZMod p, lineWeight 0 0 1 r s) = ((p:ℝ)-1)^2 := by
  rw [lineWeight_sum]
  ring

theorem root_lines (p : ℕ) [NeZero p] :
    (∑ r : ZMod p, ∑ s : ZMod p, (if r=0 ∨ s=0 ∨ r+s=0 then 1 else 0 : ℝ)) =
      3*(p:ℝ)-2 := by
  have eqv (r s : ZMod p) : (if r=0 ∨ s=0 ∨ r+s=0 then 1 else 0 : ℝ) =
      1-lineWeight 0 0 0 r s := by
    simp only [add_eq_zero_iff_neg_eq]
    by_cases hr : r=0 <;> by_cases hs : s=0 <;> by_cases h : s= -r <;>
      simp_all [lineWeight, eq_comm]
  simp_rw [eqv, sum_sub_distrib]
  simp [lineWeight_sum]
  ring

noncomputable def residueMean {m : ℕ} [NeZero m] (f : ZMod m → ZMod m → ℝ) : ℝ :=
  (∑ r, ∑ s, f r s) / (m:ℝ)^2

theorem crt_mean {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ZMod m → ℝ) (g : ZMod n → ZMod n → ℝ) :
    residueMean (fun (r s : ZMod (m*n)) ↦
      f ((ZMod.chineseRemainder h) r).1 ((ZMod.chineseRemainder h) s).1 *
      g ((ZMod.chineseRemainder h) r).2 ((ZMod.chineseRemainder h) s).2) =
    residueMean f * residueMean g := by
  let e := (ZMod.chineseRemainder h).toEquiv
  have inner (a : ZMod m × ZMod n) :
      (∑ s : ZMod (m*n), f a.1 (e s).1 * g a.2 (e s).2) =
      (∑ s, f a.1 s) * (∑ s, g a.2 s) := by
    calc _ = ∑ b : ZMod m × ZMod n, f a.1 b.1 * g a.2 b.2 :=
          e.sum_comp (fun b ↦ f a.1 b.1 * g a.2 b.2)
         _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  unfold residueMean
  change (∑ r, ∑ s, f (e r).1 (e s).1 * g (e r).2 (e s).2) / _ = _
  simp_rw [inner]
  rw [e.sum_comp (fun a ↦ (∑ s, f a.1 s) * ∑ s, g a.2 s), Fintype.sum_prod_type]
  simp only
  rw [← Fintype.sum_mul_sum (fun r ↦ ∑ s, f r s) (fun r ↦ ∑ s, g r s)]
  push_cast
  ring

noncomputable def rowMean {d : ℕ} [NeZero d] (f : ZMod d → ℝ) : ℝ :=
  (∑ r, f r) / d

theorem rowMean_bounds {d : ℕ} [NeZero d] {f : ZMod d → ℝ} (hf : ∀ r, f r ∈ Set.Icc 0 1) :
    rowMean f ∈ Set.Icc 0 1 := by
  have hd : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨div_nonneg (sum_nonneg fun i _ ↦ (hf i).1) hd.le, (div_le_one hd).mpr ?_⟩
  calc ∑ r, f r ≤ ∑ _ : ZMod d, (1:ℝ) := sum_le_sum fun i _ ↦ (hf i).2
       _ = _ := by simp

theorem sum_one_period {d : ℕ} [NeZero d] (f : ZMod d → ℝ) :
    ∑ r ∈ range d, f r = ∑ r, f r := by
  refine sum_bij (fun i _ ↦ (i : ZMod d)) (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi j hj he
    simpa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val he
  · intro i _
    exact ⟨i.val, mem_range.mpr i.val_lt, ZMod.natCast_zmod_val i⟩

theorem box_row_error {d : ℕ} [NeZero d] {f : ZMod d → ℝ}
    (hf : ∀ r, f r ∈ Set.Icc 0 1) (N : ℕ) :
    |(∑ r ∈ range N, f r) - N * rowMean f| ≤ d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have block (q : ℕ) : ∑ r ∈ range (d*q), f r = (d*q:ℕ) * rowMean f := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [sum_one_period]
      unfold rowMean
      field_simp
  let q := N/d
  let a := Nat.mod N d
  have hde : d*q + a = N := Nat.div_add_mod N d
  have ha : (a:ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  rw [← hde, sum_range_add, block]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have h0 : 0 ≤ ∑ i ∈ range a, f i := sum_nonneg fun _ _ ↦ (hf _).1
  have h1 : ∑ i ∈ range a, f i ≤ a := by
    calc _ ≤ ∑ _i ∈ range a, (1:ℝ) := sum_le_sum fun _ _ ↦ (hf _).2
         _ = _ := by simp
  have ha0 : (0:ℝ) ≤ a := by positivity
  obtain ⟨hm0,hm1⟩ := rowMean_bounds hf
  rw [abs_le]
  constructor <;> nlinarith only [ha,h0,h1,mul_nonneg ha0 hm0,
    mul_le_mul_of_nonneg_left hm1 ha0]

theorem box_error {d : ℕ} [NeZero d] {f : ZMod d → ZMod d → ℝ}
    (hf : ∀ r s, f r s ∈ Set.Icc 0 1) (N : ℕ) :
    |(∑ r ∈ range N, ∑ s ∈ range N, f r s) - (N:ℝ)^2 * residueMean f| ≤ 2*N*d := by
  let m (r : ZMod d) := rowMean (f r)
  have hm : ∀ r, m r ∈ Set.Icc 0 1 := fun r ↦ rowMean_bounds (hf r)
  have hm' : rowMean m = residueMean f := by
    unfold rowMean residueMean
    simp only [m, rowMean, ← sum_div]
    ring
  have e₁ : |(∑ r ∈ range N, ∑ s ∈ range N, f r s) - N * ∑ r ∈ range N, m r| ≤ N*d := by
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ _ := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _r ∈ range N, (d:ℝ) := sum_le_sum fun r _ ↦ box_row_error (hf r) N
         _ = _ := by simp
  have e₂ := box_row_error hm N
  rw [hm'] at e₂
  have e₃ := mul_le_mul_of_nonneg_left e₂ (Nat.cast_nonneg N (α:=ℝ))
  rw [abs_le] at e₁ ⊢
  rw [← abs_of_nonneg (Nat.cast_nonneg N (α:=ℝ)), ← abs_mul, abs_le] at e₃
  simp only [Nat.abs_cast] at e₃
  constructor <;> nlinarith only [e₁.1,e₁.2,e₃.1,e₃.2]

def HasResidueMean (d : ℕ) (F : ℕ → ℕ → ℝ) (μ : ℝ) : Prop :=
  ∃ _hd : NeZero d, ∃ f : ZMod d → ZMod d → ℝ,
    (∀ r s : ℕ, F r s = f r s) ∧ (∀ r s, f r s ∈ Set.Icc 0 1) ∧ residueMean f = μ

theorem HasResidueMean.mul {m n : ℕ} {F G : ℕ → ℕ → ℝ} {a b : ℝ}
    (hF : HasResidueMean m F a) (hG : HasResidueMean n G b) (h : m.Coprime n) :
    HasResidueMean (m*n) (fun r s ↦ F r s * G r s) (a*b) := by
  obtain ⟨hm,f,hfn,hf,rfl⟩ := hF
  obtain ⟨hn,g,hgn,hg,rfl⟩ := hG
  let e := ZMod.chineseRemainder h
  refine ⟨inferInstance, fun r s ↦ f (e r).1 (e s).1 * g (e r).2 (e s).2, ?_, ?_, crt_mean h f g⟩
  · intro r s
    simp [hfn, hgn, map_natCast]
  · intro r s
    exact ⟨mul_nonneg (hf _ _).1 (hg _ _).1,
      (mul_le_of_le_one_left (hg _ _).1 (hf _ _).2).trans (hg _ _).2⟩

theorem squarefree_mean {P : Finset ℕ} {F : ℕ → ℕ → ℕ → ℝ} {μ : ℕ → ℝ}
    (hp : ∀ p ∈ P, p.Prime) (hμ : ∀ p ∈ P, HasResidueMean p (F p) (μ p)) :
    HasResidueMean (∏ p ∈ P, p) (fun r s ↦ ∏ p ∈ P, F p r s) (∏ p ∈ P, μ p) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨inferInstance,fun _ _ ↦ 1,fun _ _ ↦ rfl,fun _ _ ↦ ⟨by norm_num,le_rfl⟩,
      by simp [residueMean]⟩
  | @insert p t hpt ih =>
    have hp' : p.Prime := hp p (mem_insert_self ..)
    have hprime : ∀ q ∈ t, q.Prime := fun q h ↦ hp _ (mem_insert_of_mem h)
    have cop : p.Coprime (∏ q ∈ t, q) := Nat.coprime_prod_right_iff.mpr (fun q h ↦
      (Nat.coprime_primes hp' (hprime q h)).mpr (fun he ↦ hpt (he ▸ h)))
    simp only [prod_insert hpt]
    exact (hμ p (mem_insert_self ..)).mul (ih hprime (fun q h ↦ hμ q (mem_insert_of_mem h))) cop

theorem HasResidueMean.box {d : ℕ} {F : ℕ → ℕ → ℝ} {μ : ℝ}
    (h : HasResidueMean d F μ) (N : ℕ) :
    |(∑ r ∈ range N, ∑ s ∈ range N, F r s) - (N:ℝ)^2 * μ| ≤ 2*N*d := by
  obtain ⟨hd,f,he,hf,rfl⟩ := h
  simp only [he]
  exact box_error hf N

noncomputable def sieveSum (U : Finset (Finset ℕ)) (v : ℕ → ℝ) : ℝ :=
  ∑ t ∈ U, (-1:ℝ)^t.card * ∏ p ∈ t, v p

theorem sieve_crt_error (U : Finset (Finset ℕ)) (F : ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (hP : ∀ t ∈ U, ∀ p ∈ t, p.Prime) (hμ : ∀ t ∈ U, ∀ p ∈ t, HasResidueMean p (F p) (μ p))
    (D : ℕ) (hD : ∀ t ∈ U, (∏ p ∈ t, p) ≤ D) (N : ℕ) :
    |(∑ r ∈ range N, ∑ s ∈ range N, sieveSum U (fun p ↦ F p r s)) -
      (N:ℝ)^2 * sieveSum U μ| ≤ 2*N*D^2 := by
  have hcard : U.card ≤ D := by
    calc U.card = (U.image (fun t ↦ ∏ p ∈ t, p)).card := by
           symm
           apply card_image_of_injOn
           intro a ha b hb he
           simpa [Nat.primeFactors_prod (hP a ha), Nat.primeFactors_prod (hP b hb)] using
             congrArg Nat.primeFactors he
         _ ≤ (Ioc 0 D).card := card_le_card (by
           rintro _ hx
           obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
           exact mem_Ioc.mpr ⟨prod_pos (fun p hp ↦ (hP t ht p hp).pos),hD t ht⟩)
         _ = D := by simp
  have bound_t (t) (ht : t ∈ U) := (squarefree_mean (hP t ht) (hμ t ht)).box N
  unfold sieveSum
  simp_rw [sum_comm (s := range N) (t := U)]
  rw [mul_sum, ← sum_sub_distrib]
  calc _ ≤ _ := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _t ∈ U, (2:ℝ)*N*D := by
         apply sum_le_sum
         intro t ht
         simp_rw [← mul_sum]
         rw [mul_left_comm ((N:ℝ)^2), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
         exact (bound_t t ht).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD t ht) (by positivity))
       _ ≤ _ := by
         simp only [sum_const,nsmul_eq_mul]
         have hc : (U.card:ℝ) ≤ D := by exact_mod_cast hcard
         nlinarith only [mul_le_mul_of_nonneg_right hc (show 0≤(2:ℝ)*N*D by positivity)]

def choices (s : Finset ℕ) (k : ℕ) := s.powerset.filter (fun t ↦ t.card ≤ k)

theorem choices_eval (s : Finset ℕ) (k : ℕ) (v : ℕ → ℝ) :
    sieveSum (choices s k) v = truncProd s v k := by
  unfold sieveSum choices truncProd
  have h := sum_fiberwise_eq_sum_filter s.powerset (range (k+1)) card
    (fun t ↦ (-1:ℝ)^t.card * ∏ p ∈ t, v p)
  simp only [mem_range,Nat.lt_succ_iff] at h
  rw [← h]
  apply sum_congr rfl
  intro j _
  rw [symTerm, mul_sum, powersetCard_eq_filter]
  exact sum_congr rfl (fun t ht ↦ by rw [(mem_filter.mp ht).2])

theorem multiblock_expansion {κ : Type*} [DecidableEq κ] (I : Finset κ) (P : κ → Finset ℕ)
    (k M : κ → ℕ) (hM : ∀ i ∈ I, 1 ≤ M i ∧ ∀ p ∈ P i, p ≤ M i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j)) :
    ∃ U : Finset (Finset ℕ),
      (∀ t ∈ U, t ⊆ I.biUnion P ∧ (∏ p ∈ t, p) ≤ ∏ i ∈ I, M i ^ k i) ∧
      ∀ v : ℕ → ℝ, sieveSum U v = ∏ i ∈ I, truncProd (P i) v (k i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, ?_, ?_⟩
    · simp
    · simp [sieveSum]
  | @insert i I hi ih =>
    have hiI (j) (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    obtain ⟨V,hV,hEval⟩ := ih (fun j hj ↦ hM _ (hiI j hj))
      (fun j hj l hl ↦ hd _ (hiI _ hj) _ (hiI _ hl))
    let W := choices (P i) (k i)
    have hW (a) (ha : a ∈ W) : a ⊆ P i ∧ a.card ≤ k i :=
      (mem_filter.mp ha).imp_left mem_powerset.mp
    have hdis : Disjoint (P i) (I.biUnion P) := by
      refine disjoint_left.mpr fun p hp h ↦ ?_
      obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd i (mem_insert_self ..) j (hiI _ hj) (ne_of_mem_of_not_mem hj hi).symm) hp hpj
    let combine (ab : Finset ℕ × Finset ℕ) := ab.1 ∪ ab.2
    let U := (W ×ˢ V).image combine
    have hab {a b} (ha : a ∈ W) (hb : b ∈ V) := hdis.mono (hW a ha).1 (hV b hb).1
    refine ⟨U, ?_, ?_⟩
    · intro t ht
      obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp ht
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      change a ∪ b ⊆ _ ∧ (∏ p ∈ a ∪ b, p) ≤ _
      rw [biUnion_insert, prod_union (hab ha hb), prod_insert hi]
      refine ⟨union_subset_union (hW a ha).1 (hV b hb).1, Nat.mul_le_mul ?_ (hV b hb).2⟩
      calc ∏ p ∈ a, p ≤ ∏ _p ∈ a, M i := prod_le_prod fun p hp ↦
              (hM i (mem_insert_self ..)).2 p ((hW a ha).1 hp)
           _ = M i ^ a.card := by simp
           _ ≤ _ := Nat.pow_le_pow_right (hM i (mem_insert_self ..)).1 (hW a ha).2
    · intro v
      rw [prod_insert hi, ← choices_eval, ← hEval]
      unfold sieveSum
      rw [sum_image, sum_product, sum_mul_sum]
      · apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro b hb
        dsimp only [combine]
        rw [card_union_of_disjoint (hab ha hb), prod_union (hab ha hb), pow_add]
        ring
      · rintro ⟨a,b⟩ hh ⟨c,d⟩ hh' he
        obtain ⟨ha,hb⟩ := mem_product.mp hh
        obtain ⟨hc,hd'⟩ := mem_product.mp hh'
        have split (a b) (ha : a ∈ W) (hb : b ∈ V) :
            (a ∪ b) ∩ P i = a ∧ (a ∪ b) \ P i = b := by
          have hab' := disjoint_left.mp hdis
          have has := (hW a ha).1
          have hbs := (hV b hb).1
          constructor <;> ext p <;> simp only [mem_inter, mem_union, mem_sdiff]
          · exact ⟨fun ⟨h,hp⟩ ↦ h.elim id (fun hb' ↦ False.elim (hab' hp (hbs hb'))),
              fun h ↦ ⟨Or.inl h,has h⟩⟩
          · exact ⟨fun ⟨h,hp⟩ ↦ h.resolve_left (fun ha' ↦ hp (has ha')),
              fun h ↦ ⟨Or.inr h,fun hp ↦ hab' hp (hbs h)⟩⟩
        change a ∪ b = c ∪ d at he
        apply Prod.ext
        · simpa only [(split _ _ ha hb).1, (split _ _ hc hd').1] using congrArg (fun s ↦ s ∩ P i) he
        · simpa only [(split _ _ ha hb).2, (split _ _ hc hd').2] using congrArg (fun s ↦ s \ P i) he

theorem depth_bound (j : ℕ) :
    4*2^j*3^30*12^(257+2*j) ≤ (257+2*j).factorial := by
  induction j with
  | zero =>
    have hf (a b : ℕ) : a^b ≤ (a+b).factorial := by
      induction b with
      | zero => simpa using (show 1 ≤ a.factorial from Nat.factorial_pos a)
      | succ b ih =>
        rw [pow_succ, Nat.add_succ, Nat.factorial_succ, Nat.mul_comm (a^b)]
        exact Nat.mul_le_mul (by omega) ih
    calc _ ≤ 64^193 := by norm_num [pow_succ 12 256]
         _ ≤ _ := hf 64 193
  | succ j ih =>
    let n := 257+2*j
    have he : 257+2*(j+1) = n+1+1 := by dsimp [n]; omega
    have hc : 288 ≤ (n+2)*(n+1) := by dsimp [n]; nlinarith
    rw [he, Nat.factorial_succ, Nat.factorial_succ, pow_succ 12, pow_succ 12, pow_succ 2]
    calc
      _ = 288 * (4*2^j*3^30*12^n) := by ring
      _ ≤ ((n+2)*(n+1))*n.factorial := Nat.mul_le_mul hc ih
      _ = _ := by ring

theorem block_upper (s : Finset ι) (w : ι → ℝ) (j : ℕ)
    (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ 3/5) (hs : ∑ p ∈ s, w p ≤ 12) :
    truncProd s w (2*(128+j)) ≤
      (1 + (1/2:ℝ)^j/4) * ∏ p ∈ s, (1-w p) := by
  have h0 (p) (hp : p ∈ s) : 0 < 1-w p := by linarith [(hw p hp).2]
  have hlog (p) (hp : p ∈ s) : -(5/2)*w p ≤ Real.log (1-w p) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (h0 p hp))
    rw [le_sub_comm, ← one_div, div_le_iff₀ (h0 p hp)]
    nlinarith only [mul_nonneg (hw p hp).1 (sub_nonneg.mpr (hw p hp).2)]
  have hp := sum_le_sum hlog
  rw [← mul_sum, ← Real.log_prod (fun p hp ↦ (h0 p hp).ne')] at hp
  have hprod := Real.exp_le_exp.mpr (show (-30:ℝ) ≤ _ from
    (show (-30:ℝ) ≤ -(5/2)*∑ p ∈ s, w p by linarith).trans hp)
  rw [Real.exp_log (prod_pos h0)] at hprod
  have hprod' : (3:ℝ)⁻¹^30 ≤ ∏ p ∈ s, (1-w p) := by
    apply le_trans _ hprod
    rw [Real.exp_neg, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
    calc Real.exp 30 = (Real.exp 1)^30 := by rw [← Real.exp_nat_mul]; norm_num
         _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  let k := 257+2*j
  have hk : 2*(128+j)+1 = k := by dsimp [k]; omega
  have hterm := factorial_mul_symTerm_le s w (fun p hp ↦ (hw p hp).1) k
  have hterm' := hterm.trans (pow_le_pow_left₀ (sum_nonneg fun p hp ↦ (hw p hp).1) hs k)
  have hfact : (4:ℝ)*2^j*3^30*12^k ≤ k.factorial := by exact_mod_cast depth_bound j
  have hsym : 0 ≤ symTerm s w k := by
    apply sum_nonneg
    intro t ht
    exact prod_nonneg (fun p hp ↦ (hw p ((mem_powersetCard.mp ht).1 hp)).1)
  have hsmall : symTerm s w k ≤ (1/2:ℝ)^j/4*((3:ℝ)⁻¹^30) := by
    have hmul := (mul_le_mul_of_nonneg_right hfact hsym).trans hterm'
    rw [one_div,inv_pow,inv_pow]
    field_simp
    apply le_of_mul_le_mul_right (a := (12:ℝ)^k) _ (by positivity)
    linarith only [hmul]
  have htail := truncation_error s w (fun p hp ↦ ⟨(hw p hp).1, (hw p hp).2.trans (by norm_num)⟩) (128+j)
  rw [hk] at htail
  linarith only [htail, hsmall.trans (mul_le_mul_of_nonneg_left hprod' (by positivity : 0≤(1/2:ℝ)^j/4))]

theorem finite_block_sieve (J N : ℕ) (P : ℕ → Finset ℕ) (M : ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (hM : ∀ j ∈ range J, 1 ≤ M j ∧ ∀ p ∈ P j, p ≤ M j)
    (hd : ∀ i ∈ range J, ∀ j ∈ range J, i ≠ j → Disjoint (P i) (P j))
    (hP : ∀ j ∈ range J, ∀ p ∈ P j, p.Prime ∧ HasResidueMean p (F p) (μ p))
    (hm : ∀ j ∈ range J, ∀ p ∈ P j, 0 ≤ μ p ∧ μ p ≤ 3/5)
    (hs : ∀ j ∈ range J, ∑ p ∈ P j, μ p ≤ 12) :
    (∑ r ∈ range N, ∑ s ∈ range N, ∏ j ∈ range J, ∏ p ∈ P j, (1-F p r s)) ≤
      (N:ℝ)^2 * (Real.exp (1/2) * ∏ j ∈ range J, ∏ p ∈ P j, (1-μ p)) +
      2*N*(↑(∏ j ∈ range J, M j^(2*(128+j))) : ℝ)^2 := by
  obtain ⟨U,hU,eval⟩ := multiblock_expansion (range J) P (fun j ↦ 2*(128+j)) M hM hd
  have prime (t) (ht : t ∈ U) (p) (hp : p ∈ t) : p.Prime ∧ HasResidueMean p (F p) (μ p) := by
    obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp ((hU t ht).1 hp)
    exact hP j hj p hp'
  have err := sieve_crt_error U F μ (fun t ht p hp ↦ (prime t ht p hp).1)
    (fun t ht p hp ↦ (prime t ht p hp).2) _ (fun t ht ↦ (hU t ht).2) N
  have hF (j) (hj : j ∈ range J) (p) (hp : p ∈ P j) (r s : ℕ) : F p r s ∈ Set.Icc 0 1 := by
    obtain ⟨_,f,he,hf,_⟩ := (hP j hj p hp).2
    rw [he]; exact hf _ _
  have major (r s : ℕ) : (∏ j ∈ range J, ∏ p ∈ P j, (1-F p r s)) ≤
      sieveSum U (fun p ↦ F p r s) := by
    rw [eval]
    apply prod_le_prod₀
    · intro j hj
      exact prod_nonneg fun p hp ↦ sub_nonneg.mpr (hF j hj p hp r s).2
    · intro j hj
      exact (bonferroni _ _ (fun p hp ↦ hF j hj p hp r s) _).1
  have model : sieveSum U μ ≤ Real.exp (1/2) * ∏ j ∈ range J, ∏ p ∈ P j, (1-μ p) := by
    rw [eval]
    have fac (j) (hj : j ∈ range J) : 0 ≤ ∏ p ∈ P j, (1-μ p) := prod_nonneg fun p hp ↦
      sub_nonneg.mpr ((hm j hj p hp).2.trans (by norm_num))
    have tr (j) (hj : j ∈ range J) : 0 ≤ truncProd (P j) μ (2*(128+j)) :=
      (fac j hj).trans (bonferroni _ _ (fun p hp ↦
        ⟨(hm j hj p hp).1, (hm j hj p hp).2.trans (by norm_num)⟩) _).1
    calc _ ≤ ∏ j ∈ range J, ((1 + (1/2:ℝ)^j/4) * ∏ p ∈ P j, (1-μ p)) :=
            prod_le_prod₀ tr (fun j hj ↦ block_upper _ _ j (hm j hj) (hs j hj))
         _ ≤ _ := by
            rw [prod_mul_distrib]
            apply mul_le_mul_of_nonneg_right _ (prod_nonneg fac)
            calc _ ≤ ∏ j ∈ range J, Real.exp ((1/2:ℝ)^j/4) := prod_le_prod₀
                      (fun i hi ↦ by positivity) (fun i hi ↦ by linarith [Real.add_one_le_exp ((1/2:ℝ)^i/4)])
                 _ ≤ _ := by
                    rw [← Real.exp_sum, ← sum_div, Real.exp_le_exp]
                    have hh := sum_le_hasSum (range J) (fun n _ ↦ pow_nonneg (by norm_num : 0≤(1/2:ℝ)) n)
                      (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
                    norm_num at hh
                    linarith
  calc _ ≤ ∑ r ∈ range N, ∑ s ∈ range N, sieveSum U (fun p ↦ F p r s) :=
          sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ major r s
       _ ≤ _ := by linarith only [(abs_le.mp err).2,
          mul_le_mul_of_nonneg_left model (sq_nonneg (N:ℝ))]

def primeBand (B : ℕ) := (B^2+1).primesBelow.filter (fun p ↦ B<p)

theorem band_prime (B p : ℕ) : p ∈ primeBand B ↔ p.Prime ∧ B < p ∧ p ≤ B^2 := by
  simp [primeBand,Nat.mem_primesBelow,and_comm,and_left_comm]

theorem band_harmonic {B : ℕ} (hB : 2 ≤ B) :
    ∑ p ∈ primeBand B, (p:ℝ)⁻¹ ≤ 4 := by
  have hlog := Real.log_pos (show (1:ℝ)<B by exact_mod_cast (show 1<B by omega))
  apply le_of_mul_le_mul_left (a := Real.log B) _ hlog
  rw [mul_sum]
  calc _ ≤ ∑ p ∈ primeBand B, Real.log p/p := sum_le_sum fun p hp ↦ by
          rw [div_eq_mul_inv]; gcongr
          exact_mod_cast (band_prime B p |>.mp hp).2.1.le
       _ ≤ ∑ p ∈ (B^2+1).primesBelow, Real.log (p : ℕ)/p := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          intro p hp _
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le))
            (by positivity)
       _ ≤ _ := by
          have h := prime_log_sum (Y:=B^2) (by nlinarith)
          rw [Nat.cast_pow,Real.log_pow] at h
          linarith

def endpoint (i : ℕ) : ℕ := 4^(2^i)

theorem endpoint_succ (i : ℕ) : endpoint (i+1) = endpoint i ^ 2 := by
  simp [endpoint, pow_succ 2, pow_mul]

theorem endpoint_four (i : ℕ) : 4 ≤ endpoint i :=
  (show 4^1 ≤ 4^(2^i) from Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos i))

theorem endpoint_mono : StrictMono endpoint := strictMono_nat_of_lt_succ fun n ↦ by
  rw [endpoint_succ]; nlinarith [endpoint_four n]

def blocks (J j : ℕ) := primeBand (endpoint (J-1-j))

theorem blocks_partition (J : ℕ) :
    (range J).biUnion (blocks J) = (endpoint J+1).primesBelow.filter (fun p ↦ 4<p) := by
  ext p
  simp only [mem_biUnion,mem_range,blocks,band_prime,← endpoint_succ,mem_filter,Nat.mem_primesBelow]
  constructor
  · rintro ⟨j,hj,hp,hlo,hhi⟩
    have h1 := endpoint_mono.monotone (show J-1-j+1 ≤ J by omega)
    have h2 := endpoint_four (J-1-j)
    exact ⟨⟨by omega,hp⟩,by omega⟩
  · rintro ⟨⟨_,_⟩,_⟩
    have exists' : ∃ i, p ≤ endpoint i := ⟨J,by omega⟩
    let n := Nat.find exists'
    have hn : p ≤ endpoint n := Nat.find_spec exists'
    have hnJ : n ≤ J := Nat.find_min' exists' (by omega)
    have h0 : n ≠ 0 := fun h ↦ by rw [h] at hn; norm_num [endpoint] at hn; omega
    refine ⟨J-n, by omega, by assumption, ?_, ?_⟩
    · have h := Nat.find_min exists' (m:=n-1) (by change n-1 < n; omega)
      rw [show J-1-(J-n)=n-1 by omega]
      omega
    · rwa [show J-1-(J-n)+1=n by omega]

theorem blocks_disjoint (J : ℕ) (i j : ℕ) (hi : i<J) (hj : j<J) (hne : i≠j) :
    Disjoint (blocks J i) (blocks J j) := by
  refine disjoint_left.mpr fun p hpi hpj ↦ ?_
  obtain ⟨_,h1,h2⟩ := (band_prime _ _).mp hpi
  obtain ⟨_,h3,h4⟩ := (band_prime _ _).mp hpj
  rw [← endpoint_succ] at h2 h4
  rcases lt_or_gt_of_ne hne with h | h
  · have := endpoint_mono.monotone (show J-1-j+1 ≤ J-1-i by omega)
    omega
  · have := endpoint_mono.monotone (show J-1-i+1 ≤ J-1-j by omega)
    omega

theorem depth_sum (J : ℕ) :
    (∑ j ∈ range J, 2^(J-j)*(256+2*j)) + (516+4*J) = 516*2^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, show J+1-J=1 by omega, pow_one, pow_succ 2]
    have he : (∑ j ∈ range J, 2^(J+1-j)*(256+2*j)) =
        2*∑ j ∈ range J, 2^(J-j)*(256+2*j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show J+1-j = J-j+1 by omega, pow_succ]
      ring
    rw [he]
    omega

theorem modulus_budget (J : ℕ) :
    (∏ j ∈ range J, (endpoint (J-j))^(2*(128+j))) ≤ (endpoint J)^516 := by
  simp only [endpoint, ← pow_mul, prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide)
  simp_rw [show ∀ j : ℕ, 2*(128+j) = 256+2*j by intro j; omega]
  have := depth_sum J
  omega

noncomputable def lineLoss (p : ℕ) (u v w : ℝ) (r s : ℕ) : ℝ :=
  1-lineWeight u v w (r:ZMod p) s

noncomputable def lineLossMean (p : ℕ) (u v w : ℝ) : ℝ :=
  ((3-u-v-w)*(p-1)+1)/(p:ℝ)^2

theorem loss_has_mean {p : ℕ} (hp : p.Prime) {u v w : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) :
    HasResidueMean p (lineLoss p u v w) (lineLossMean p u v w) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨inferInstance,fun r s ↦ 1-lineWeight u v w r s,fun _ _ ↦ rfl, ?_, ?_⟩
  · intro r s
    have h := lineWeight_bounds hu hv hw r s
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · simp [residueMean,lineLossMean,sum_sub_distrib,lineWeight_sum]
    ring

theorem loss_bounds {p : ℕ} (hp : 5 ≤ p) {u v w : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) :
    0 ≤ lineLossMean p u v w ∧ lineLossMean p u v w ≤ 3*(p:ℝ)⁻¹ := by
  have hp' : (5:ℝ)≤p := by exact_mod_cast hp
  have h0 : 0 ≤ 3-u-v-w := by linarith [hu.2,hv.2,hw.2]
  have h1 : 3-u-v-w ≤ 3 := by linarith [hu.1,hv.1,hw.1]
  have hp0 : 0 < (p:ℝ) := by linarith
  unfold lineLossMean
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg h0 (by linarith)) zero_le_one) (sq_nonneg _)
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (sq_pos_of_pos hp0) hp0]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (show 0≤(p:ℝ)-1 by linarith)) hp0.le,hp0.le]

noncomputable def lowCut (L : ℕ) (small large : ℝ) (p : ℕ) := if p ≤ L then small else large

noncomputable def axisWeight (L : ℕ) (a b c : ℝ) (p r s : ℕ) : ℝ :=
  lineWeight (lowCut L 0 a p) (lowCut L 0 b p) (lowCut L 1 c p) (r:ZMod p) s

noncomputable def axisMeanLoss (L : ℕ) (a b c : ℝ) (p : ℕ) : ℝ :=
  lineLossMean p (lowCut L 0 a p) (lowCut L 0 b p) (lowCut L 1 c p)

theorem cut_bounds {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (L p : ℕ) :
    lowCut L a b p ∈ Set.Icc 0 1 := by unfold lowCut; split <;> assumption

set_option maxRecDepth 4096 in
theorem raw_box_sieve (J N L : ℕ) {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) :
    (∑ r ∈ range N, ∑ s ∈ range N, ∏ p ∈ (range J).biUnion (blocks J), axisWeight L a b c p r s) ≤
      (N:ℝ)^2 * (Real.exp (1/2) * ∏ p ∈ (range J).biUnion (blocks J), (1-axisMeanLoss L a b c p)) +
      2*N*(endpoint J : ℝ)^1032 := by
  let μ := axisMeanLoss L a b c
  let F (p r s : ℕ) := 1-axisWeight L a b c p r s
  have dis (i) (hi : i ∈ range J) (j) (hj : j ∈ range J) (hij : i≠j) :=
    blocks_disjoint J i j (mem_range.mp hi) (mem_range.mp hj) hij
  have prim (j p : ℕ) (hp : p ∈ blocks J j) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨h1,h2,_⟩ := (band_prime _ _).mp hp
    have h4 := endpoint_four (J-1-j)
    exact ⟨h1,by omega⟩
  have loc (p) (hp : p.Prime) : HasResidueMean p (F p) (μ p) :=
    loss_has_mean hp (cut_bounds (by constructor <;> norm_num) ha L p)
      (cut_bounds (by constructor <;> norm_num) hb L p) (cut_bounds (by constructor <;> norm_num) hc L p)
  have loss (p) (hp : 5≤p) : 0≤ μ p ∧ μ p ≤ 3*(p:ℝ)⁻¹ :=
    loss_bounds hp (cut_bounds (by constructor <;> norm_num) ha L p)
      (cut_bounds (by constructor <;> norm_num) hb L p) (cut_bounds (by constructor <;> norm_num) hc L p)
  have hx := finite_block_sieve J N (blocks J) (fun j ↦ endpoint (J-j)) F μ
    (fun j hj ↦ ⟨by have := endpoint_four (J-j); omega, fun p hp ↦ by
      have he := (band_prime _ _).mp hp |>.2.2
      rw [← endpoint_succ,show J-1-j+1=J-j by have := mem_range.mp hj; omega] at he
      exact he⟩) dis (fun j _ p hp ↦ ⟨(prim j p hp).1,loc p (prim j p hp).1⟩)
    (fun j _ p hp ↦ by
      have hh := (prim j p hp).2
      refine ⟨(loss p hh).1,(loss p hh).2.trans ?_⟩
      rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast (show 0<p by omega) : 0<(p:ℝ))]
      linarith [show (5:ℝ)≤p by exact_mod_cast hh])
    (fun j _ ↦ by
      calc _ ≤ ∑ p ∈ blocks J j, 3*(p:ℝ)⁻¹ := sum_le_sum fun p hp ↦ (loss p (prim j p hp).2).2
           _ ≤ _ := by rw [← mul_sum]; unfold blocks; linarith [band_harmonic (show 2≤endpoint (J-1-j) by
             have := endpoint_four (J-1-j); omega)])
  have fold' (g : ℕ → ℝ) : (∏ p ∈ (range J).biUnion (blocks J), g p) =
      ∏ j ∈ range J, ∏ p ∈ blocks J j, g p := prod_biUnion (fun i hi j hj hij ↦ dis i hi j hj hij)
  simp only [fold']
  simp only [F, sub_sub_cancel, μ] at hx
  have hpow : (↑(∏ j ∈ range J, (endpoint (J-j))^(2*(128+j))) : ℝ)^2 ≤
      (endpoint J : ℝ)^1032 := by
    calc _ ≤ ((endpoint J : ℝ)^516)^2 := pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast modulus_budget J) 2
         _ = _ := (pow_mul (endpoint J : ℝ) 516 2).symm
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by positivity)))

theorem loss_factor_exp {p : ℕ} (hp : p.Prime) {a b c : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    1-lineLossMean p a b c ≤ Real.exp (-(3-a-b-c)*Real.log (localMass p) + 8*(p:ℝ)⁻¹^2) := by
  let u := (p:ℝ)⁻¹
  let d := 3-a-b-c
  have hd : 0 ≤ d := by dsimp [d]; linarith [ha.2,hb.2,hc.2]
  have hd' : d ≤ 3 := by dsimp [d]; linarith [ha.1,hb.1,hc.1]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu : u ≤ 1/2 := by
    dsimp [u]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      (show (2:ℝ)≤p by exact_mod_cast hp.two_le)
  have hlu : Real.log (localMass p) ≤ u+2*u^2 := by
    have h0 : 0<1-u := by linarith
    have h := Real.one_sub_inv_le_log_of_pos h0
    have hi : (1-u)⁻¹ ≤ 1+u+2*u^2 := by
      rw [← one_div,div_le_iff₀ h0]
      nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)]
    rw [localMass,Real.log_inv]
    change -Real.log (1-u) ≤ _
    linarith
  have he : lineLossMean p a b c = d*u+(1-d)*u^2 := by
    dsimp [lineLossMean,d,u]
    field_simp
    ring
  apply le_trans _ (Real.add_one_le_exp _)
  rw [he]
  change 1-(d*u+(1-d)*u^2) ≤ -d*Real.log (localMass p)+8*u^2+1
  nlinarith only [mul_le_mul_of_nonneg_left hlu hd,mul_le_mul_of_nonneg_right hd' (sq_nonneg u)]

theorem model_product (J L : ℕ) (hL : 4≤L) {a b c : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    (∏ p ∈ (range J).biUnion (blocks J), (1-axisMeanLoss L a b c p)) ≤
      Real.exp (16 + 2*potential 4 - (3-a-b-c)*potential (endpoint J) +
        (1-a-b-c)*potential (min L (endpoint J))) := by
  let Q := endpoint J
  let S := (range J).biUnion (blocks J)
  let d := 3-a-b-c
  let D (p) := lowCut L 2 d p
  have z0 : (0:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,by norm_num⟩
  have z1 : (1:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,by norm_num⟩
  have parts (p) (hp : p ∈ S) : p.Prime ∧ 4<p ∧ p≤Q := by
    rw [show S = (Q+1).primesBelow.filter (fun p ↦ 4<p) from blocks_partition J] at hp
    obtain ⟨hp,h4⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesBelow hp,h4,Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hp)⟩
  have hpoint (p) (hp : p ∈ S) :
      1-axisMeanLoss L a b c p ≤ Real.exp (-(D p)*Real.log (localMass p)+8*(p:ℝ)⁻¹^2) := by
    have h := loss_factor_exp (parts p hp).1
      (cut_bounds z0 ha L p) (cut_bounds z0 hb L p) (cut_bounds z1 hc L p)
    by_cases hLp : p≤L
    · norm_num [axisMeanLoss,D,lowCut,hLp] at h ⊢
      exact h
    · simpa [axisMeanLoss,D,d,lowCut,hLp] using h
  have model := prod_le_prod₀ (s:=S) (fun p hp ↦ by
    have h5 := (parts p hp).2.1
    have h := (loss_bounds h5 (cut_bounds z0 ha L p) (cut_bounds z0 hb L p) (cut_bounds z1 hc L p)).2
    have hp' : (5:ℝ)≤p := by exact_mod_cast h5
    have h' : 3*(p:ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one (by linarith)]; linarith
    exact sub_nonneg.mpr (h.trans h')) hpoint
  apply model.trans
  rw [← Real.exp_sum,Real.exp_le_exp]
  have subset : (4+1).primesBelow ⊆ (Q+1).primesBelow :=
    fun p hp ↦ Nat.mem_primesBelow.mpr ((Nat.mem_primesBelow.mp hp).imp_left (fun h ↦ by
      have hq : 4≤Q := endpoint_four J; omega))
  have hs : S = (Q+1).primesBelow \ (4+1).primesBelow := by
    rw [show S = (Q+1).primesBelow.filter (fun p ↦ 4<p) from blocks_partition J]
    ext p
    simp only [mem_filter,mem_sdiff,Nat.mem_primesBelow,Nat.lt_succ_iff]
    grind
  have sumQ : (∑ p ∈ (Q+1).primesBelow, D p * Real.log (localMass p)) =
      d*potential Q + (2-d)*potential (min L Q) := by
    have h := layer_sum (min L Q) Q Q (min_le_right ..) 2 d
    simp only [min_self,min_assoc] at h
    have he (p) (hp : p ∈ (Q+1).primesBelow) : D p = layer (min L Q) Q 2 d p := by
      have hpQ := Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hp)
      simp [D,lowCut,layer,le_min_iff,hpQ]
    calc _ = _ := sum_congr rfl (fun p hp ↦ congrArg (· * Real.log (localMass p)) (he p hp))
         _ = _ := by rw [h]; ring
  have sum4 : (∑ p ∈ (4+1).primesBelow, D p * Real.log (localMass p)) = 2*potential 4 := by
    rw [potential_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp4 := Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hp)
    simp [D,lowCut,hp4.trans hL]
  have tail : (∑ p ∈ S, D p * Real.log (localMass p)) =
      d*potential Q+(2-d)*potential (min L Q)-2*potential 4 := by
    rw [hs,sum_sdiff_eq_sub subset,sumQ,sum4]
  simp only [sum_add_distrib,neg_mul,sum_neg_distrib,← mul_sum,tail]
  change -(d*potential Q+(2-d)*potential (min L Q)-2*potential 4)+
    8*(∑ p ∈ S, (p:ℝ)⁻¹^2) ≤ 16+2*potential 4-d*potential Q+(1-a-b-c)*potential (min L Q)
  dsimp [d]
  linarith [inv_sq_sum S]

theorem truncated_primeWeight (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ)
    (hw : ∀ p, p.Prime → w p ∈ Set.Icc 0 1) (n : ℕ) :
    primeWeight w n ≤ ∏ p ∈ P, (if p ∣ n then w p else 1) := by
  let S := P.filter (fun p ↦ p ∣ n)
  have hpS (p) (hp : p ∈ S) := hP p (mem_filter.mp hp).1
  obtain ⟨k,hk⟩ := prod_primes_dvd (s:=S) n (fun p hp ↦ (hpS p hp).prime) (fun _ h ↦ (mem_filter.mp h).2)
  have hprod : primeWeight w (∏ p ∈ S, p) = ∏ p ∈ S, w p := by
    rw [map_prod]
    exact prod_congr rfl fun p hp ↦ primeWeight_prime w (hpS p hp)
  have hle : primeWeight w k ≤ 1 := by
    by_cases h0 : k=0
    · simp [h0]
    change (if k=0 then 0 else (k.primeFactorsList.map w).prod) ≤ 1
    simp only [h0,↓reduceIte]
    simpa using List.prod_map_le_prod_map₀ w (fun _ ↦ (1:ℝ))
      (fun p (hp : p ∈ k.primeFactorsList) ↦ (hw _ (Nat.prime_of_mem_primeFactorsList hp)).1)
      (fun p hp ↦ (hw _ (Nat.prime_of_mem_primeFactorsList hp)).2)
  nth_rw 1 [hk]
  rw [map_mul,hprod,← prod_filter]
  exact mul_le_of_le_one_right (prod_nonneg fun p hp ↦ (hw _ (hpS p hp)).1) hle

noncomputable def tripleWeight (L : ℕ) (a b c : ℝ) (r s : ℕ) :=
  if r.Coprime s then primeWeight (lowCut L 0 a) r * primeWeight (lowCut L 0 b) s *
    primeWeight (lowCut L 1 c) (r+s) else 0

theorem truncated_three_forms (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (L : ℕ)
    {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (r s : ℕ) : tripleWeight L a b c r s ≤ ∏ p ∈ P, axisWeight L a b c p r s := by
  let A := lowCut L 0 a
  let B := lowCut L 0 b
  let C := lowCut L 1 c
  have hA p : A p ∈ Set.Icc 0 1 := cut_bounds (by constructor <;> norm_num) ha L p
  have hB p : B p ∈ Set.Icc 0 1 := cut_bounds (by constructor <;> norm_num) hb L p
  have hC p : C p ∈ Set.Icc 0 1 := cut_bounds (by constructor <;> norm_num) hc L p
  unfold tripleWeight
  split_ifs with hcop
  · have hf (p) (hp : p ∈ P) : axisWeight L a b c p r s =
        (if p ∣ r then A p else 1) * (if p ∣ s then B p else 1) * (if p ∣ r+s then C p else 1) := by
      have hh := (hP p hp).not_dvd_one
      have ex : ¬ (p ∣ r ∧ p ∣ s) := fun h ↦ hh (hcop.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
      have hzero : ((s:ZMod p) = -(r:ZMod p)) ↔ p ∣ r+s := by
        rw [← ZMod.natCast_eq_zero_iff (r+s) p, Nat.cast_add,add_eq_zero_iff_neg_eq,eq_comm]
      simp only [axisWeight,lineWeight,ZMod.natCast_eq_zero_iff,hzero]
      by_cases hr : p∣r <;> by_cases hs : p∣s <;> by_cases hx : p∣r+s <;>
        simp_all [A,B,C,Nat.dvd_add_left,Nat.dvd_add_right]
    rw [prod_congr rfl hf,prod_mul_distrib,prod_mul_distrib]
    have a0 := primeWeight_nonneg (fun p _ ↦ (hA p).1) r
    have a1 := truncated_primeWeight P hP _ (fun p _ ↦ hA p) r
    have b0 := primeWeight_nonneg (fun p _ ↦ (hB p).1) s
    have b1 := truncated_primeWeight P hP _ (fun p _ ↦ hB p) s
    have c0 := primeWeight_nonneg (fun p _ ↦ (hC p).1) (r+s)
    have c1 := truncated_primeWeight P hP _ (fun p _ ↦ hC p) (r+s)
    exact mul_le_mul (mul_le_mul a1 b1 b0 (a0.trans a1)) c1 c0
      (mul_nonneg (a0.trans a1) (b0.trans b1))
  · exact prod_nonneg fun p _ ↦ (lineWeight_bounds (hA p) (hB p) (hC p) _ _).1

theorem three_form_box (J N L : ℕ) (hL : 4 ≤ L) {a b c : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    (∑ r ∈ range N, ∑ s ∈ range N, tripleWeight L a b c r s) ≤
      (N:ℝ)^2*Real.exp (1/2+16+2*potential 4-(3-a-b-c)*potential (endpoint J)+
        (1-a-b-c)*potential (min L (endpoint J))) + 2*N*(endpoint J : ℝ)^1032 := by
  let P := (range J).biUnion (blocks J)
  have hP (p) (hp : p ∈ P) : p.Prime := by
    obtain ⟨j,_,hp⟩ := mem_biUnion.mp hp
    exact ((band_prime _ _).mp hp).1
  apply le_trans (sum_le_sum (fun r (_ : r ∈ range N) ↦ sum_le_sum (fun s (_ : s ∈ range N) ↦
    truncated_three_forms P hP L ha hb hc r s)))
  have h := mul_le_mul_of_nonneg_left (model_product J L hL ha hb hc) (Real.exp_pos (1/2)).le
  rw [← Real.exp_add] at h
  have he (v t u : ℝ) : 1/2+(16+2*v-t+u)=1/2+16+2*v-t+u := by ring
  rw [he] at h
  exact (raw_box_sieve J N L ha hb hc).trans (add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg _)) le_rfl)

theorem choose_endpoint {X : ℕ} (hX : 4^8192 ≤ X) :
    ∃ j, endpoint j^8192 ≤ X ∧ X < endpoint j^16384 := by
  have hex : ∃ i, X < endpoint i^8192 := by
    refine ⟨X+1,(Nat.lt_succ_self X).trans_le ?_⟩
    exact (endpoint_mono.id_le _).trans (Nat.le_self_pow (by decide) _)
  let n := Nat.find hex
  have hn : X < endpoint n^8192 := Nat.find_spec hex
  have h0 : n≠0 := by intro he; rw [he] at hn; exact hn.not_ge hX
  refine ⟨n-1,le_of_not_gt (Nat.find_min hex (m:=n-1) (by change n-1<n; omega)),?_⟩
  have he : endpoint n ^8192 = endpoint (n-1)^16384 := by
    calc _ = endpoint ((n-1)+1)^8192 := by rw [show n-1+1=n by omega]
         _ = _ := by rw [endpoint_succ,← pow_mul]
  rwa [← he]

theorem potential_gap {Q X : ℕ} (hQ : 2 ≤ Q) (hX : 2 ≤ X) (hup : X ≤ Q^16384) :
    potential X-potential Q ≤ Real.log (243*16384) := by
  have hxpos : 0<eulerMass X := prod_pos (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp))
  have hqpos : 0<eulerMass Q := prod_pos (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp))
  have hpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hlog : Real.log X ≤ 16384*Real.log Q := by
    have h := Real.log_le_log hpos (show (X:ℝ) ≤ (Q:ℝ)^16384 by exact_mod_cast hup)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hq := (Real.log_le_log (show (0:ℝ)<Q by exact_mod_cast (show 0<Q by omega))
    (show (Q:ℝ) ≤ Q+1 by linarith)).trans (eulerMass_lower Q)
  rw [potential,potential,← Real.log_div hxpos.ne' hqpos.ne',Real.log_le_log_iff
    (div_pos hxpos hqpos) (by norm_num),div_le_iff₀ hqpos]
  linarith [eulerMass_upper hX]

theorem three_form_uniform : ∃ C : ℝ, 0<C ∧ ∀ X L : ℕ, 4^8192 ≤ X → 4≤L → L≤X →
    ∀ a b c : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      (∑ r ∈ range X, ∑ s ∈ range X, tripleWeight L a b c r s) ≤
        C*X^2*Real.exp (-(3-a-b-c)*potential X + (1-a-b-c)*potential L) := by
  let G := Real.log (243*16384)
  let C₁ := Real.exp (1/2+16+2*potential 4+5*G)
  refine ⟨C₁+2*1458^3,by dsimp [C₁]; positivity,?_⟩
  intro X L hX hL hLX a b c ha hb hc
  obtain ⟨j,hlo,hhi⟩ := choose_endpoint hX
  let Q := endpoint j
  let d := 3-a-b-c
  let e := 1-a-b-c
  let V := -d*potential X+e*potential L
  have hd : 0≤d ∧ d≤3 := ⟨by dsimp [d]; linarith [ha.2,hb.2,hc.2],
    by dsimp [d]; linarith [ha.1,hb.1,hc.1]⟩
  have he : -2≤e ∧ e≤1 := ⟨by dsimp [e]; linarith [ha.2,hb.2,hc.2],
    by dsimp [e]; linarith [ha.1,hb.1,hc.1]⟩
  have hQ : 4≤Q := endpoint_four j
  have hX' : 2≤X := by omega
  have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hQX : Q≤X := (Nat.le_self_pow (by decide : 8192≠0) Q).trans hlo
  have hG : potential X-potential Q ≤ G := potential_gap (by omega) hX' hhi.le
  have gd : 0≤potential X-potential Q := sub_nonneg.mpr (potential_mono hQX)
  have gm : 0≤potential L-potential (min L Q) := sub_nonneg.mpr (potential_mono (min_le_left ..))
  have gm' : potential L-potential (min L Q) ≤ G := by
    rcases le_total L Q with h | h
    · rw [min_eq_left h,sub_self]; linarith
    · rw [min_eq_right h]; linarith [potential_mono hLX]
  have main : Real.exp (1/2+16+2*potential 4-d*potential Q+e*potential (min L Q)) ≤ C₁*Real.exp V := by
    rw [show C₁ = Real.exp (1/2+16+2*potential 4+5*G) by rfl,← Real.exp_add,Real.exp_le_exp]
    dsimp only [V]
    nlinarith only [mul_le_mul_of_nonneg_right hd.2 gd,
      mul_le_mul_of_nonneg_right he.1 gm,hG,gm']
  have hlow : -(3*potential X) ≤ V := by
    change -(3*potential X) ≤ -d*potential X+e*potential L
    by_cases he0 : 0≤e
    · linarith only [mul_nonneg he0 (potential_nonneg L),
        mul_le_mul_of_nonneg_right hd.2 (potential_nonneg X)]
    · have hh := mul_le_mul_of_nonpos_left (potential_mono hLX) (le_of_not_ge he0)
      dsimp only [d,e] at *
      linarith only [hh,potential_nonneg X]
  have mass : Real.exp (3*potential X) ≤ (1458:ℝ)^3*(X:ℝ)^(1/2:ℝ) := by
    have hh := Real.log_le_rpow_div (x:=(X:ℝ)) (ε:=1/6) hX0.le (by norm_num)
    have hp3 : 0<eulerMass X := prod_pos (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp))
    have he₃ : Real.exp (3*potential X) = (eulerMass X)^3 := by
      rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.exp_nat_mul,potential,Real.exp_log hp3]
    rw [he₃]
    have heq : ((X:ℝ)^(1/6:ℝ))^3 = (X:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hX0.le]; norm_num
    rw [← heq,← mul_pow]
    exact pow_le_pow_left₀ hp3.le (by linarith only [hh,eulerMass_upper hX']) _
  have hqpow : (Q:ℝ)^1032 ≤ (X:ℝ)^(1/2:ℝ) := by
    have hQ' : 1≤(Q:ℝ) := by exact_mod_cast (show 1≤Q by omega)
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) hX0.le (by norm_num),Real.rpow_two,← pow_mul]
    exact (pow_le_pow_right₀ hQ' (by decide : 1032*2 ≤ 8192)).trans (by exact_mod_cast hlo)
  have err : (Q:ℝ)^1032 ≤ 1458^3*X*Real.exp V := by
    have h := mul_le_mul hqpow mass (Real.exp_pos _).le (Real.rpow_nonneg hX0.le _)
    have hsq : (X:ℝ)^(1/2:ℝ)*(X:ℝ)^(1/2:ℝ) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [mul_left_comm,hsq] at h
    calc _ ≤ (1458^3*X)/Real.exp (3*potential X) := (le_div_iff₀ (Real.exp_pos _)).mpr h
         _ = 1458^3*X*Real.exp (-(3*potential X)) := by rw [Real.exp_neg,div_eq_mul_inv]
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlow) (by positivity)
  have box := three_form_box j X L hL ha hb hc
  change _ ≤ (X:ℝ)^2*Real.exp (1/2+16+2*potential 4-d*potential Q+e*potential (min L Q)) +
    2*X*(Q:ℝ)^1032 at box
  change _ ≤ (C₁+2*1458^3)*X^2*Real.exp V
  linarith only [box,mul_le_mul_of_nonneg_left main (sq_nonneg (X:ℝ)),
    mul_le_mul_of_nonneg_left err (show (0:ℝ)≤2*X by positivity)]

theorem potential_log_bounds {n : ℕ} (hn : 2≤n) :
    Real.log (Real.log n) ≤ potential n ∧ potential n ≤ Real.log 243 + Real.log (Real.log n) := by
  have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl := Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
  have hm : 0<eulerMass n := prod_pos (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp))
  refine ⟨Real.log_le_log hl ((Real.log_le_log hpos (by linarith)).trans (eulerMass_lower n)),?_⟩
  rw [← Real.log_mul (by norm_num) hl.ne']
  exact Real.log_le_log hm (eulerMass_upper hn)

theorem three_form_log_bound :
    ∃ C : ℝ, 0<C ∧ ∀ X L : ℕ, 4^8192 ≤ X → 4≤L → L≤X →
      ∀ a b c : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 →
      (∑ r ∈ range X, ∑ s ∈ range X, tripleWeight L a b c r s) ≤
        C*X^2*(Real.log X)^(a+b+c-3)*(Real.log L)^(1-a-b-c) := by
  obtain ⟨C,hC,h⟩ := three_form_uniform
  refine ⟨243*C,by positivity,?_⟩
  intro X L hX hL hLX a b c ha hb hc
  have hL2 : 2 ≤ L := by omega
  have hX2 := hL2.trans hLX
  have h0X := Real.log_pos (show (1:ℝ)<X by exact_mod_cast (show 1<X by omega))
  have h0L := Real.log_pos (show (1:ℝ)<L by exact_mod_cast (show 1<L by omega))
  obtain ⟨hXlo,_⟩ := potential_log_bounds hX2
  obtain ⟨hLlo,hLhi⟩ := potential_log_bounds hL2
  have hd : 0 ≤ 3-a-b-c := by linarith [ha.2,hb.2,hc.2]
  have hle : (1-a-b-c)*(potential L-Real.log (Real.log L)) ≤ Real.log 243 := by
    have := mul_le_mul_of_nonneg_right (show 1-a-b-c≤1 by linarith [ha.1,hb.1,hc.1])
      (sub_nonneg.mpr hLlo)
    linarith
  have he : -(3-a-b-c)*potential X+(1-a-b-c)*potential L ≤
      Real.log 243 + Real.log (Real.log X)*(a+b+c-3) + Real.log (Real.log L)*(1-a-b-c) := by
    linarith only [hle,mul_le_mul_of_nonneg_left hXlo hd]
  apply (h X L hX hL hLX a b c ha hb hc).trans
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_add (Real.log 243 + _) _,Real.exp_add (Real.log 243) _,Real.exp_log (by norm_num : (0:ℝ)<243),
    ← Real.rpow_def_of_pos h0X,← Real.rpow_def_of_pos h0L] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ C*(X:ℝ)^2 by positivity)]

end P301

namespace P301

open Filter
open scoped Topology

private theorem log_lower {q : ℝ} (hq : 1<q) (n : ℕ) :
    2*(∑ i ∈ Finset.range n, ((q-1)/(q+1))^(2*i+1) / (2*i+1)) ≤ Real.log q := by
  have h0 : 0 ≤ (q-1)/(q+1) := div_nonneg (by linarith) (by linarith)
  have h1 : (q-1)/(q+1)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h := Real.sum_range_le_log_div h0 h1 n
  have he : (1+(q-1)/(q+1))/(1-(q-1)/(q+1))=q := by field_simp; ring
  rw [he] at h
  linarith

private theorem log_upper {q : ℝ} (hq : 1<q) (n : ℕ) :
    Real.log q ≤ 2*((∑ i ∈ Finset.range n, ((q-1)/(q+1))^(2*i+1) / (2*i+1)) +
      ((q-1)/(q+1))^(2*n+1)/(1-((q-1)/(q+1))^2)) := by
  have h0 : 0 ≤ (q-1)/(q+1) := div_nonneg (by linarith) (by linarith)
  have h1 : (q-1)/(q+1)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h := Real.log_div_le_sum_range_add h0 h1 n
  have he : (1+(q-1)/(q+1))/(1-(q-1)/(q+1))=q := by field_simp; ring
  rw [he] at h
  linarith

theorem parameter_window :
    1.0001*Real.log 1.0001 > 1.0001-1 ∧
    1.16312*Real.log 1.34305 > 1.34305-1 ∧
    3.3912*Real.log 1.34305 > 1 ∧ 3.3912*Real.log 1.34288 < 1 ∧
    1.0001*Real.log 2.48909 + 1.16312*Real.log 1.34288 +
      2/(2.48909*1.34288) + 1/2.48909 + 1/1.34288 - 4 < -1 := by
  have h₁ := log_lower (by norm_num : (1:ℝ)<1.0001) 1
  have h₂ := log_lower (by norm_num : (1:ℝ)<1.34305) 5
  have h₃ := log_upper (by norm_num : (1:ℝ)<1.34288) 5
  have h₄ := log_upper (by norm_num : (1:ℝ)<2.48909) 8
  norm_num [Finset.sum_range_succ] at h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

open Finset

def smallPeriod (L : ℕ) : ℕ := ∏ p ∈ (L+1).primesBelow, p

theorem period_positive (L : ℕ) : 0 < smallPeriod L :=
  prod_pos (fun _ hp ↦ (Nat.prime_of_mem_primesBelow hp).pos)

theorem coprime_period (L n : ℕ) : (smallPeriod L).Coprime n ↔ Rough (L+1) n := by
  rw [smallPeriod,Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp hpn
    by_contra! hh
    exact hp.coprime_iff_not_dvd.mp (h p (Nat.mem_primesBelow.mpr ⟨hh,hp⟩)) hpn
  · intro h p hp
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hp
    exact hpr.coprime_iff_not_dvd.mpr (fun hpn ↦ hlt.not_ge (h p hpr hpn))

theorem rough_source_iff {n L : ℕ} (hn : n≠0) : Source L 0 n ↔ Rough (L+1) n := by
  constructor
  · intro h p hp hpn
    by_contra! hl
    exact zero_ne_one (h p ((Nat.mem_primeFactorsList_iff_dvd hn hp).mpr hpn) (by omega))
  · intro h p hp hple
    have := h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    omega

noncomputable def rho (L : ℕ) : ℝ := (eulerMass L)⁻¹

theorem rho_pos (L : ℕ) : 0 < rho L := inv_pos.mpr
  (prod_pos (s:=(L+1).primesBelow) (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp)))

theorem period_density (L : ℕ) : ((smallPeriod L).totient:ℝ)/(smallPeriod L) = rho L := by
  have h := Nat.totient_eq_mul_prod_factors (smallPeriod L)
  rw [show (smallPeriod L).primeFactors = (L+1).primesBelow from
      Nat.primeFactors_prod (fun _ hp ↦ Nat.prime_of_mem_primesBelow hp)] at h
  have he : ((smallPeriod L).totient:ℝ) = (smallPeriod L:ℝ) *
      ∏ p ∈ (L+1).primesBelow, (1-(p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv]
      using congrArg (fun q : ℚ ↦ (q:ℝ)) h
  unfold rho eulerMass
  simp only [← prod_inv_distrib,inv_inv,he]
  field_simp [(period_positive L).ne']

noncomputable def roughPrefix (L N : ℕ) : Finset ℕ := by
  classical exact (range N).filter (Rough (L+1))

theorem rough_prefix_error (L N : ℕ) :
    |((roughPrefix L N).card:ℝ) - N*rho L| ≤ smallPeriod L := by
  classical
  let d := smallPeriod L
  let _ : NeZero d := ⟨(period_positive L).ne'⟩
  let f (x : ZMod d) : ℝ := if d.Coprime x.val then 1 else 0
  have hf (x) : f x ∈ Set.Icc 0 1 := by dsimp [f]; split_ifs <;> constructor <;> norm_num
  have he (n : ℕ) : f n = if d.Coprime n then 1 else 0 := by
    simp only [f,ZMod.val_natCast,Nat.Coprime]
    have eqg : d.gcd (HMod.hMod n d) = d.gcd n := (Nat.gcd_comm ..).trans (Nat.gcd_rec d n).symm
    simp only [eqg]
  have hm : rowMean f = rho L := by
    rw [rowMean,← sum_one_period]
    simp only [he,sum_boole]
    exact period_density L
  have hh := box_row_error hf N
  rw [hm] at hh
  simp only [he, d,coprime_period,sum_boole] at hh
  exact hh

noncomputable def roughHeads (L N : ℕ) : Finset ℕ :=
  roughPrefix L ((N+1)/2) \ roughPrefix L (N/3+1)

theorem rough_heads_many (L : ℕ) : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*rho L/8 ≤ (roughHeads L N).card := by
  classical
  have hp := rho_pos L
  obtain ⟨n,hn⟩ := exists_nat_gt ((48*(smallPeriod L:ℝ)+48*rho L)/rho L)
  filter_upwards [eventually_ge_atTop (max n 12)] with N hN
  have hN' : 12≤N := (le_max_right ..).trans hN
  have hnN : n≤N := (le_max_left ..).trans hN
  have big := (div_lt_iff₀ hp).mp (hn.trans_le (show (n:ℝ)≤N by exact_mod_cast hnN))
  have sub : roughPrefix L (N/3+1) ⊆ roughPrefix L ((N+1)/2) := by
    intro x hx
    obtain ⟨h,hx'⟩ := mem_filter.mp hx
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hx'⟩
  rw [roughHeads,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have h₁ := (abs_le.mp (rough_prefix_error L ((N+1)/2))).1
  have h₂ := (abs_le.mp (rough_prefix_error L (N/3+1))).2
  push_cast at h₂
  have top : (N:ℝ) ≤ 2*(((N+1)/2:ℕ):ℝ) := by exact_mod_cast (show N≤2*((N+1)/2) by omega)
  have bot : 3*((N/3:ℕ):ℝ) ≤ N := by exact_mod_cast (show 3*(N/3)≤N by omega)
  linarith only [hp,big,h₁,h₂,mul_le_mul_of_nonneg_right top hp.le,mul_le_mul_of_nonneg_right bot hp.le]

def conflictHeads (H T : Finset ℕ) : Finset ℕ :=
  H.filter fun a ↦ ∃ b ∈ T, ∃ c ∈ T, b < c ∧ b*c = a*(b+c)

theorem cut_on_source {n L x : ℕ} {small z : ℝ} (hn : 0<n) (hcap : n≤x)
    (hs : Source L small n) : primeWeight (lowCut L small z) n = z^(omegaBand L x n) := by
  rw [← layer_on_source hn.ne' hs]
  simp only [primeWeight,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk,hn.ne',↓reduceIte]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := (Nat.le_of_mem_primeFactorsList hp).trans hcap
  simp [lowCut,layer,h]

theorem joint_edge {L X t r s : ℕ} {h v Ah At Kh Kt : ℝ}
    (hh : 0≤h) (hv : 0≤v) (ht : 0<t) (hr : 0<r) (hrs : r<s) (hcop : r.Coprime s)
    (hL : L≤X) (hX : X≤r+s) (rough : Rough (L+1) (t*r*s))
    (head : Centered L Ah Kh (t*r*s)) (top : Centered L At Kt (t*r*(r+s))) :
    1 ≤ Real.exp (h*Kh+v*Kt+(Ah*h+At*v)*(potential (r+s)-potential L)) *
      primeWeight (layer L X 0 (Real.exp (-(h+v)))) t *
      tripleWeight L (Real.exp (-(h+v))) (Real.exp (-h)) (Real.exp (-v)) r s := by
  let x := r+s
  have hs := hr.trans hrs
  have hsp : 0<x := Nat.add_pos_left hr _
  have tr := Nat.mul_pos ht hr
  have src {n : ℕ} (hn : 0<n) (hd : n ∣ t*r*s) :=
    (rough_source_iff hn.ne').mpr (rough.of_dvd hd)
  have ts : Source L 0 t := src ht <| dvd_trans (dvd_mul_right t r) (dvd_mul_right (t*r) s)
  have rs : Source L 0 r := src hr <| dvd_trans (dvd_mul_left r t) (dvd_mul_right (t*r) s)
  have ss : Source L 0 s := src hs <| dvd_mul_left s (t*r)
  change 1 ≤ _ * _ * tripleWeight L _ _ _ r s
  rw [tripleWeight,ite_eq_left hcop,cut_on_source hr (Nat.le_add_right r s) rs,
    cut_on_source hs (Nat.le_add_left s r) ss,
    cut_on_source hsp (le_refl x) (show Source L 1 x from fun _ _ _ ↦ rfl),
    layer_on_source ht.ne' ts]
  have hhead := head x (hL.trans hX)
  have htop := top x (hL.trans hX)
  rw [omegaBand_mul tr.ne' hs.ne',omegaBand_mul ht.ne' hr.ne'] at hhead
  rw [omegaBand_mul tr.ne' hsp.ne',omegaBand_mul ht.ne' hr.ne'] at htop
  push_cast at hhead htop
  have hmon : (omegaBand L X t:ℝ) ≤ omegaBand L x t := by exact_mod_cast omegaBand_mono hX
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
  dsimp only [x] at *
  linarith only [mul_le_mul_of_nonneg_left hhead hh, mul_le_mul_of_nonneg_left htop hv,
    mul_le_mul_of_nonneg_left hmon (add_nonneg hh hv)]

def edgeBlock (X Y : ℕ) (H T : Finset ℕ) :=
  ((Ioc 0 Y) ×ˢ ((range (4*X)) ×ˢ (range (4*X)))).filter fun (t,r,s) ↦
    X≤r ∧ r<2*X ∧ r<s ∧ s<2*r ∧ r.Coprime s ∧ t*r*s∈H ∧ t*r*(r+s)∈T

theorem tripleWeight_nonneg {L r s : ℕ} {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ tripleWeight L a b c r s := by
  have h (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (n) : 0 ≤ primeWeight (lowCut L x y) n :=
    primeWeight_nonneg (fun p _ ↦ by unfold lowCut; split <;> assumption) n
  unfold tripleWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (h 0 a le_rfl ha r) (h 0 b le_rfl hb s)) (h 1 c zero_le_one hc _)
  · rfl

theorem edge_block_bound {L X Y : ℕ} {H T : Finset ℕ} {h v Ah At Kh Kt : ℝ}
    (hh : 0≤h) (hv : 0≤v) (hM : 0≤Ah*h+At*v) (hX : 0<X) (hLX : L≤X)
    (hH : ∀ n ∈ H, Rough (L+1) n ∧ Centered L Ah Kh n)
    (hT : ∀ n ∈ T, Centered L At Kt n) :
    ((edgeBlock X Y H T).card:ℝ) ≤
      Real.exp (h*Kh+v*Kt+(Ah*h+At*v)*(potential (8*X)-potential L)) *
      (∑ t ∈ Ioc 0 Y, primeWeight (layer L X 0 (Real.exp (-(h+v)))) t) *
      ∑ r ∈ range (4*X), ∑ s ∈ range (4*X),
        tripleWeight L (Real.exp (-(h+v))) (Real.exp (-h)) (Real.exp (-v)) r s := by
  let D := Real.exp (h*Kh+v*Kt+(Ah*h+At*v)*(potential (8*X)-potential L))
  let f := primeWeight (layer L X 0 (Real.exp (-(h+v))))
  let W := tripleWeight L (Real.exp (-(h+v))) (Real.exp (-h)) (Real.exp (-v))
  have hf (n) : 0 ≤ f n := primeWeight_nonneg (fun p _ ↦ by
    unfold layer; split_ifs <;> positivity) n
  have hw (r s) : 0 ≤ W r s := tripleWeight_nonneg (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
  let value (u : ℕ × ℕ × ℕ) := D*f u.1*W u.2.1 u.2.2
  have h1 (u) (hu : u ∈ edgeBlock X Y H T) : 1 ≤ value u := by
    rcases u with ⟨t,r,s⟩
    obtain ⟨hc,hlo,hhi,hrs,hs,co,ha,hb⟩ := mem_filter.mp hu
    have ht := (mem_Ioc.mp (mem_product.mp hc).1).1
    have hcap : r+s ≤ 8*X := by omega
    have hj := joint_edge hh hv ht (hX.trans_le hlo) hrs co hLX (by omega) (hH _ ha).1 (hH _ ha).2 (hT _ hb)
    apply hj.trans
    change _ ≤ D*f t*W r s
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (potential_mono hcap) _) hM))) (hf t)) (hw r s)
  calc _ = ∑ _u ∈ edgeBlock X Y H T, (1:ℝ) := by simp
       _ ≤ ∑ u ∈ edgeBlock X Y H T, value u := sum_le_sum h1
       _ ≤ ∑ u ∈ (Ioc 0 Y) ×ˢ ((range (4*X)) ×ˢ (range (4*X))), value u :=
           sum_le_sum_of_subset_of_nonneg (filter_subset ..)
             (fun u _ _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf _)) (hw _ _))
       _ = _ := by
           simp only [sum_product,value]
           simp_rw [← Finset.mul_sum]
           rw [← sum_mul,← mul_sum]

theorem heads_covered {k l N : ℕ} {H T : Finset ℕ} (hN : N≤2^k)
    (hH : ∀ n ∈ H, N<3*n ∧ 2*n<N ∧ Rough (2^l+1) n)
    (hT : ∀ n ∈ T, N≤2*n ∧ n≤N) :
    (conflictHeads H T).card ≤ ∑ j ∈ Icc l (k/2), (edgeBlock (2^j) (2^(k-2*j+1)) H T).card := by
  let block (j : ℕ) := edgeBlock (2^j) (2^(k-2*j+1)) H T
  let heads (j : ℕ) := (block j).image fun (t,r,s) ↦ t*r*s
  have sub : conflictHeads H T ⊆ (Icc l (k/2)).biUnion heads := by
    intro a ha
    obtain ⟨ha,b,hb,c,hc,hbc,he⟩ := mem_filter.mp ha
    obtain ⟨ha3,ha2,hrough⟩ := hH _ ha
    have hN0 : 0<N := by omega
    have hb0 : 0<b := by have := (hT _ hb).1; omega
    obtain ⟨t,r,s,ht,hr,hrs,hco,hat,hbt,hct⟩ := exact_coordinates hb0 hbc he
    have hnarrow := narrow_coordinates hat hct ((hT _ hc).2.trans_lt ha3)
    have hr1 : r ≠ 1 := by omega
    have hrrough : Rough (2^l+1) r := hrough.of_dvd (hat ▸ dvd_trans (dvd_mul_left r t) (dvd_mul_right ..))
    have hrL := (hrrough r.minFac (Nat.minFac_prime hr1) (Nat.minFac_dvd r)).trans (Nat.minFac_le hr)
    let j := r.log2
    have hj : 2^j ≤ r := (Nat.le_log2 hr.ne').mp le_rfl
    have hrj : r < 2^(j+1) := lt_of_not_ge (fun h ↦ (show ¬j+1≤j by omega) ((Nat.le_log2 hr.ne').mpr h))
    have hlj : l≤j := (Nat.le_log2 hr.ne').mpr (by omega)
    have hs := hj.trans hrs.le
    have hprod : 2^(2*j)*t ≤ 2^k := by
      calc _ = t*2^j*2^j := by rw [two_mul,pow_add]; ring
           _ ≤ t*r*s := Nat.mul_le_mul (Nat.mul_le_mul_left t hj) hs
           _ ≤ _ := by rw [← hat]; omega
    have h2jk : 2*j≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_mul_of_pos_right _ ht).trans hprod)
    have htY : t≤2^(k-2*j+1) := by
      have heq : 2^k = 2^(2*j)*2^(k-2*j) := by rw [← pow_add]; congr 1; omega
      rw [heq] at hprod
      exact (Nat.le_of_mul_le_mul_left hprod (by positivity : 0<2^(2*j))).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hlj,by omega⟩,mem_image.mpr ⟨(t,r,s),?_,hat.symm⟩⟩
    rw [pow_succ] at hrj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨ht,htY⟩,mem_product.mpr
      ⟨mem_range.mpr (show r<4*2^j by omega),mem_range.mpr (show s<4*2^j by omega)⟩⟩,hj,by omega,hrs,hnarrow,hco,hat ▸ ha,hbt ▸ hb⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ ↦ card_image_le)))

theorem power_interval {l k : ℕ} (hl : 1≤l) (hlk : l≤k) {s : ℝ}
    (hs : s≤0) (hne : s≠-1) :
    (∑ j ∈ Icc l k, (j:ℝ)^s) ≤ (l:ℝ)^s + ((k:ℝ)^(s+1)-(l:ℝ)^(s+1))/(s+1) := by
  have hl' : (0:ℝ)<l := by exact_mod_cast hl
  have ant : AntitoneOn (fun t : ℝ ↦ t^s) (Set.Icc l k) :=
    fun x hx y _ h ↦ Real.rpow_le_rpow_of_nonpos (hl'.trans_le hx.1) h hs
  have hi := AntitoneOn.sum_le_integral_Ico hlk ant
  rw [integral_rpow (Or.inr ⟨hne,by
    rw [Set.uIcc_of_le (by exact_mod_cast hlk : (l:ℝ) ≤ k)]
    exact fun h ↦ hl'.not_ge h.1⟩)] at hi
  have heq : (∑ j ∈ Ico l k, ((j+1:ℕ):ℝ)^s) = ∑ j ∈ Ioc l k, (j:ℝ)^s := by
    rw [Finset.sum_Ico_add' (fun j : ℕ ↦ (j:ℝ)^s) l k 1]
    congr 1
    ext j
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hlk,← heq]
  exact add_le_add le_rfl hi

theorem power_tail {E : ℝ} (hE : E < -1) {l k : ℕ} (hl : 1≤l) :
    (∑ j ∈ Icc l k, (j:ℝ)^E) ≤ (1+1/(-E-1))*(l:ℝ)^(E+1) := by
  have hden : 0 < -E-1 := by linarith
  by_cases hlk : l≤k
  · have h := power_interval hl hlk (s:=E) (by linarith) hE.ne
    apply h.trans
    have hfirst := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤l by exact_mod_cast hl)
      (show E≤E+1 by linarith)
    have hn := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) k) (E+1)
    have hh : ((k:ℝ)^(E+1)-(l:ℝ)^(E+1))/(E+1) ≤ (l:ℝ)^(E+1)/(-E-1) := by
      calc _ = ((l:ℝ)^(E+1)-(k:ℝ)^(E+1))/(-E-1) := by rw [show -E-1 = -(E+1) by ring,div_neg]; ring
           _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ hn) hden.le
    calc _ ≤ _ := add_le_add hfirst hh
         _ = _ := by ring
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hlk),sum_empty]
    positivity

theorem power_head {g : ℝ} (hg : 0<g) (hg' : g<1) {k : ℕ} (hk : 1≤k) :
    (∑ j ∈ Icc 1 k, (j:ℝ)^(g-1)) ≤ (1+1/g)*(k:ℝ)^g := by
  have h := power_interval (le_refl 1) hk (s:=g-1) (by linarith) (by linarith)
  simp only [Nat.cast_one,Real.one_rpow,sub_add_cancel] at h
  have h1 := Real.one_le_rpow (show (1:ℝ)≤k by exact_mod_cast hk) hg.le
  have h2 := div_le_div_of_nonneg_right (show (k:ℝ)^g-1 ≤ (k:ℝ)^g by linarith) hg.le
  apply h.trans
  calc _ ≤ _ := add_le_add h1 h2
       _ = _ := by ring

theorem terminal_power_sum {g H : ℝ} (hg : 0<g) (hg' : g<1) (hH : H≤0)
    {k l : ℕ} (hk : 1≤k) :
    (∑ j ∈ (Icc l (k/2)).filter (fun j ↦ k-2*j+1<j),
      (j:ℝ)^H*((k-2*j+1:ℕ):ℝ)^(g-1)) ≤
      (3:ℝ)^(-H)*(1+1/g)*(2:ℝ)^g*(k:ℝ)^(H+g) := by
  let S := (Icc l (k/2)).filter (fun j ↦ k-2*j+1<j)
  let m (j : ℕ) := k-2*j+1
  have hm (j) (hj : j∈S) : m j∈Icc 1 (k+1) ∧ 2*j≤k ∧ k≤3*j := by
    obtain ⟨⟨_,h₁⟩,h₂⟩ := (mem_filter.mp hj).imp_left mem_Icc.mp
    simp only [m,mem_Icc]
    omega
  have hin : Set.InjOn m S := by
    intro i hi j hj he
    dsimp only [m] at he
    have := (hm _ hi).2.1
    have := (hm _ hj).2.1
    omega
  have hs : (∑ j ∈ S, (m j:ℝ)^(g-1)) ≤ (1+1/g)*(k+1:ℕ)^g := by
    apply le_trans _ (power_head hg hg' (by omega : 1≤k+1))
    rw [← sum_image (f:=fun n : ℕ ↦ (n:ℝ)^(g-1)) hin]
    exact sum_le_sum_of_subset_of_nonneg (by
      rintro _ hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact (hm j hj).1) (fun _ _ _ ↦ by positivity)
  have hkp : (0:ℝ)<k := by exact_mod_cast hk
  calc _ ≤ ∑ j ∈ S, ((k:ℝ)/3)^H * (m j:ℝ)^(g-1) := by
          apply sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hH
          have := (show (k:ℝ) ≤ 3*j by exact_mod_cast (hm j hj).2.2)
          linarith
       _ ≤ ((k:ℝ)/3)^H * ((1+1/g)*(k+1:ℕ)^g) := by rw [← mul_sum]; gcongr
       _ ≤ ((k:ℝ)/3)^H * ((1+1/g)*(2*(k:ℝ))^g) := by
          push_cast; gcongr; exact_mod_cast (show k+1≤2*k by omega)
       _ = _ := by
          rw [Real.div_rpow hkp.le (by norm_num),Real.mul_rpow (by norm_num) hkp.le,
            Real.rpow_neg (by norm_num : (0:ℝ)≤3),Real.rpow_add hkp]
          ring

namespace Ledger

noncomputable def h := Real.log 2.48909
noncomputable def v := Real.log 1.34288
noncomputable def a := Real.exp (-h)
noncomputable def b := Real.exp (-v)
noncomputable def g := Real.exp (-(h+v))
noncomputable def M := 1.0001*h+1.16312*v
noncomputable def d := 3-g-a-b
noncomputable def e := 1-g-a-b
noncomputable def H := M-d
noncomputable def E := H+g-1

theorem hpos : 0<h := Real.log_pos (by norm_num)
theorem vpos : 0<v := Real.log_pos (by norm_num)
theorem gpos : 0<g := Real.exp_pos _
theorem glt : g<1 := Real.exp_lt_one_iff.mpr (by linarith only [hpos,vpos])
theorem apos : a ∈ Set.Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith only [hpos])⟩
theorem bpos : b ∈ Set.Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith only [vpos])⟩
theorem Mpos : 0 ≤ M := by dsimp [M]; linarith only [hpos,vpos]

theorem Elt : E < -1 := by
  have hp := parameter_window.2.2.2.2
  dsimp [E,H,M,d,g,a,b,h,v]
  rw [Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2.48909),
    Real.exp_log (by norm_num : (0:ℝ)<1.34288),Real.exp_neg,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2.48909),Real.exp_log (by norm_num : (0:ℝ)<1.34288)]
  linarith only [hp]

theorem Hneg : H<0 := by
  have he := Elt
  dsimp only [E] at he
  linarith only [he,gpos]

noncomputable def logError := |Real.log (Real.log 2)|+Real.log 243+Real.log 4

theorem logError_positive : 0 < logError := by
  dsimp [logError]; positivity

theorem dyadic_potential {j s : ℕ} (hj : 1≤j) (hs : s≤3) :
    |potential (2^(j+s)) - Real.log j| ≤ logError := by
  have hn : 2≤2^(j+s) := (show 2^1≤2^(j+s) from Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨lo,hi⟩ := potential_log_bounds hn
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have jps : (0:ℝ)<j+s := by positivity
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have base : Real.log (Real.log (2^(j+s):ℕ)) =
      Real.log ((j:ℝ)+s)+Real.log (Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Real.log_mul jps.ne' h₂.ne']
  rw [base] at lo hi
  have le1 := Real.log_le_log jp (show (j:ℝ)≤j+s by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have le2 := Real.log_le_log jps (show (j:ℝ)+s≤4*j by exact_mod_cast (show j+s≤4*j by omega))
  rw [Real.log_mul (by norm_num) jp.ne'] at le2
  rw [abs_le,logError]
  constructor <;> linarith only [lo,hi,le1,le2,le_abs_self (Real.log (Real.log 2)),
    neg_abs_le (Real.log (Real.log 2)),Real.log_nonneg (by norm_num : (1:ℝ)≤243),
    Real.log_nonneg (by norm_num : (1:ℝ)≤4)]

theorem dyadic_linear (c : ℝ) {j s : ℕ} (hj : 1≤j) (hs : s≤3) :
    c*potential (2^(j+s)) ≤ c*Real.log j+|c| * logError := by
  have h : c*(potential (2^(j+s))-Real.log j) ≤ |c| * logError := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (dyadic_potential hj hs) (abs_nonneg c))
  linarith only [h]

noncomputable def errorCost := (|M|+|g-1|+|g|+|d|+|e-M|)*logError

theorem block_estimate : ∃ C : ℝ, 0<C ∧ ∀ l j k : ℕ, 16384≤l → l≤j → 2*j≤k →
    ∀ Kh Kt : ℝ, ∀ A T : Finset ℕ,
    (∀ n ∈ A, Rough (2^l+1) n ∧ Centered (2^l) 1.0001 Kh n) →
    (∀ n ∈ T, Centered (2^l) 1.16312 Kt n) →
    ((edgeBlock (2^j) (2^(k-2*j+1)) A T).card : ℝ) ≤
      C * Real.exp (h*Kh+v*Kt) * (2:ℝ)^k *
      (if j ≤ k-2*j+1 then (j:ℝ)^E*(l:ℝ)^(-E-3)
       else (j:ℝ)^H*(l:ℝ)^(-H-2)*((k-2*j+1:ℕ):ℝ)^(g-1)) := by
  obtain ⟨C,hC,box⟩ := three_form_uniform
  have hmc := meanConstant_pos
  refine ⟨32*meanConstant*C*Real.exp errorCost,by positivity,?_⟩
  intro l j k hl hj hk Kh Kt A T hA hT
  let m := k-2*j+1
  let X := 2^j
  let L := 2^l
  let Y := 2^m
  have hl1 : 1≤l := by omega
  have hj1 : 1≤j := by omega
  have hm1 : 1≤ m := by dsimp [m]; omega
  have hLX : L≤X := Nat.pow_le_pow_right (by decide) hj
  have hY : 2≤Y := Nat.pow_le_pow_right (n:=2) (by decide) hm1
  have hX : 0<X := Nat.two_pow_pos _
  have hL : 4≤L := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤l by omega)
  have hXlarge : 4^8192 ≤ 4*X := by
    calc 4^8192 = 2^(2*8192) := (pow_mul 2 2 8192).symm
         _ ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
         _ ≤ _ := by omega
  have ht := edge_block_bound hpos.le vpos.le Mpos hX hLX hA hT (Y:=Y)
  have hw := box (4*X) L hXlarge hL (by omega) g a b ⟨gpos.le,glt.le⟩ apos bpos
  have hr := layer_mean hLX hY (show (0:ℝ) ∈ Set.Icc 0 (3/2) by norm_num)
    (show g ∈ Set.Icc 0 (3/2) from ⟨gpos.le,by linarith only [glt]⟩)
  let S := M*potential (8*X)-d*potential (4*X)+(e-M)*potential L +
    (g-1)*potential (min X Y)-g*potential (min L Y)
  have wt := mul_le_mul hr hw (sum_nonneg fun r _ ↦ sum_nonneg (fun s _ ↦
    tripleWeight_nonneg gpos.le apos.1 bpos.1)) (by change 0≤ meanConstant * _ * _; positivity)
  have normal : (Y:ℝ)*(4*(X:ℝ))^2 = 32*(2:ℝ)^k := by
    have he : m+2*j=k+1 := by dsimp [m]; omega
    dsimp only [Y,X]
    push_cast
    calc _ = 16*(2:ℝ)^(m+2*j) := by rw [pow_add (2:ℝ) m (2*j),two_mul j,pow_add (2:ℝ) j j]; ring
         _ = _ := by rw [he,pow_succ]; ring
  have pre : ((edgeBlock X Y A T).card:ℝ) ≤
      32*meanConstant*C*Real.exp (h*Kh+v*Kt)*(2:ℝ)^k*Real.exp S := by
    let F := Real.exp (h*Kh+v*Kt+M*(potential (8*X)-potential L))
    rw [mul_assoc] at ht
    apply ht.trans
    apply (mul_le_mul_of_nonneg_left wt (show 0≤F from (Real.exp_pos _).le)).trans_eq
    change F*(meanConstant*Y*Real.exp ((g-1)*potential (min X Y)+(0-g)*potential (min L Y))*
        (C*(4*X:ℕ)^2*Real.exp (-d*potential (4*X)+e*potential L))) = _
    push_cast
    let R := Real.exp ((g-1)*potential (min X Y)+(0-g)*potential (min L Y))
    let W := Real.exp (-d*potential (4*X)+e*potential L)
    have eprod : F*R*W = Real.exp (h*Kh+v*Kt)*Real.exp S := by
      dsimp only [F,R,W,S]
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    calc _ = meanConstant*C*((Y:ℝ)*(4*(X:ℝ))^2)*(F*R*W) := by dsimp only [R,W]; ring
         _ = _ := by rw [normal,eprod]; ring
  have hx3 : 8*X=2^(j+3) := by rw [pow_add]; dsimp only [X]; ring
  have hx2 : 4*X=2^(j+2) := by rw [pow_add]; dsimp only [X]; ring
  have lj (c : ℝ) : c*potential X ≤ c*Real.log j+|c| * logError := dyadic_linear c hj1 (s:=0) (by decide)
  have ll (c : ℝ) : c*potential L ≤ c*Real.log l+|c| * logError := dyadic_linear c hl1 (s:=0) (by decide)
  have lm (c : ℝ) : c*potential Y ≤ c*Real.log m+|c| * logError := dyadic_linear c hm1 (s:=0) (by decide)
  have h₁ := dyadic_linear M hj1 (s:=3) (by decide)
  have h₂ := dyadic_linear (-d) hj1 (s:=2) (by decide)
  rw [← hx3] at h₁
  rw [← hx2,abs_neg] at h₂
  have bound (R : ℝ) (hr : S≤errorCost+R) :
      ((edgeBlock X Y A T).card:ℝ) ≤ 32*meanConstant*C*Real.exp errorCost *
        Real.exp (h*Kh+v*Kt)*(2:ℝ)^k*Real.exp R := by
    have hp := Real.exp_le_exp.mpr hr
    rw [Real.exp_add] at hp
    have hp' := mul_le_mul_of_nonneg_left hp
      (show 0≤32*meanConstant*C*Real.exp (h*Kh+v*Kt)*(2:ℝ)^k by positivity)
    linarith only [pre,hp']
  have jl : (0:ℝ)<j := by exact_mod_cast hj1
  have lpos : (0:ℝ)<l := by exact_mod_cast hl1
  have mpos : (0:ℝ) < m := by exact_mod_cast hm1
  change _ ≤ _ * (if j≤ m then _ else _)
  split_ifs with hjm
  · have hXY : X≤Y := Nat.pow_le_pow_right (by decide) hjm
    rw [Real.rpow_def_of_pos jl,Real.rpow_def_of_pos lpos,← Real.exp_add]
    apply bound
    dsimp only [S,errorCost,E,H]
    rw [min_eq_left hXY,min_eq_left (hLX.trans hXY)]
    have med : e = d-2 := by dsimp [e,d]; ring
    have h₃ := ll (-g)
    rw [abs_neg] at h₃
    rw [med] at *
    linarith only [h₁,h₂,ll (d-2-M),lj (g-1),h₃]
  · have hYX : Y≤X := Nat.pow_le_pow_right (by decide) (le_of_not_ge hjm)
    rw [Real.rpow_def_of_pos jl,Real.rpow_def_of_pos lpos,Real.rpow_def_of_pos mpos,← Real.exp_add,← Real.exp_add]
    apply bound
    dsimp only [S,errorCost,H]
    rw [min_eq_right hYX]
    have med : e = d-2 := by dsimp [e,d]; ring
    have h₃ := ll (e-M)
    rw [med] at h₃ ⊢
    linarith only [h₁,h₂,h₃,lm (g-1),mul_nonneg gpos.le (potential_nonneg (min L Y)),
      mul_nonneg (abs_nonneg g) logError_positive.le]

theorem sum_conflicts : ∃ C : ℝ, 0<C ∧ ∀ l k N : ℕ, 16384≤l → 1≤k → N≤2^k →
    ∀ Kh Kt : ℝ, ∀ A T : Finset ℕ,
    (∀ n ∈ A, N<3*n ∧ 2*n<N ∧ Rough (2^l+1) n ∧ Centered (2^l) 1.0001 Kh n) →
    (∀ n ∈ T, N≤2*n ∧ n≤N ∧ Centered (2^l) 1.16312 Kt n) →
    ((conflictHeads A T).card : ℝ) ≤ C*Real.exp (h*Kh+v*Kt)*(2:ℝ)^k *
      ((l:ℝ)^(-2:ℝ)+(l:ℝ)^(-H-2)*(k:ℝ)^(H+g)) := by
  obtain ⟨B,hB,hblk⟩ := block_estimate
  let U := 1+1/(-E-1)
  let V := (3:ℝ)^(-H)*(1+1/g)*(2:ℝ)^g
  have hden : 0 < -E-1 := by linarith only [Elt]
  have hU : 0<U := by dsimp [U]; positivity
  have hg := gpos
  have hV : 0<V := by dsimp [V]; positivity
  refine ⟨B*(U+V),by positivity,?_⟩
  intro l k N hl hk hN Kh Kt A T ha ht
  have hl1 : 1≤l := by omega
  have lp : (0:ℝ)<l := by exact_mod_cast hl1
  let S := Icc l (k/2)
  let F := B*Real.exp (h*Kh+v*Kt)*(2:ℝ)^k
  have hF : 0≤F := by dsimp [F]; positivity
  let m (j : ℕ) := k-2*j+1
  have he := heads_covered hN (fun n ha' ↦ ⟨(ha n ha').1,(ha n ha').2.1,(ha n ha').2.2.1⟩)
    (fun n ht' ↦ ⟨(ht n ht').1,(ht n ht').2.1⟩)
  have hu : ((conflictHeads A T).card:ℝ) ≤ ∑ j ∈ S, ((edgeBlock (2^j) (2^(m j)) A T).card:ℝ) :=
    by exact_mod_cast he
  have bsum : ((conflictHeads A T).card:ℝ) ≤ F * ∑ j ∈ S,
      (if j ≤ m j then (j:ℝ)^E*(l:ℝ)^(-E-3) else (j:ℝ)^H*(l:ℝ)^(-H-2)*(m j:ℝ)^(g-1)) := by
    rw [mul_sum]
    apply hu.trans (sum_le_sum (fun j hj ↦ ?_))
    obtain ⟨hjl,hjk⟩ := mem_Icc.mp hj
    exact hblk l j k hl hjl (by omega) Kh Kt A T (fun n hn ↦ (ha n hn).2.2) (fun n hn ↦ (ht n hn).2.2)
  have small : (∑ j ∈ S with j≤ m j, (j:ℝ)^E*(l:ℝ)^(-E-3)) ≤ U*(l:ℝ)^(-2:ℝ) := by
    rw [← sum_mul]
    have hsum : (∑ j ∈ S with j ≤ m j, (j:ℝ)^E) ≤ ∑ j ∈ S, (j:ℝ)^E :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ by positivity)
    calc _ ≤ (U*(l:ℝ)^(E+1))*(l:ℝ)^(-E-3) := mul_le_mul_of_nonneg_right
              (hsum.trans (power_tail Elt hl1)) (by positivity)
         _ = _ := by rw [mul_assoc,← Real.rpow_add lp]; congr 2; ring
  have large : (∑ j ∈ S with ¬j ≤ m j, (j:ℝ)^H*(l:ℝ)^(-H-2)*(m j:ℝ)^(g-1)) ≤
      V*((l:ℝ)^(-H-2)*(k:ℝ)^(H+g)) := by
    have hv := terminal_power_sum (l:=l) gpos glt Hneg.le hk
    simp only [not_le]
    calc _ = (l:ℝ)^(-H-2) * ∑ j ∈ S with m j < j, (j:ℝ)^H*(m j:ℝ)^(g-1) := by
             rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
         _ ≤ (l:ℝ)^(-H-2)*(V*(k:ℝ)^(H+g)) := mul_le_mul_of_nonneg_left hv (by positivity)
         _ = _ := by ring
  rw [sum_ite] at bsum
  have both := bsum.trans (mul_le_mul_of_nonneg_left (add_le_add small large) hF)
  dsimp only [F] at both
  have a0 : 0≤(B*Real.exp (h*Kh+v*Kt)*(2:ℝ)^k)*V*(l:ℝ)^(-2:ℝ) := by positivity
  have b0 : 0≤(B*Real.exp (h*Kh+v*Kt)*(2:ℝ)^k)*U*((l:ℝ)^(-H-2)*(k:ℝ)^(H+g)) := by positivity
  linarith only [both,a0,b0]

end Ledger

theorem delete_heads {N : ℕ} {H T : Finset ℕ}
    (hH : ∀ n ∈ H, N < 3*n ∧ 2*n < N ∧ Odd n)
    (hT : ∀ n ∈ T, N ≤ 2*n ∧ n ≤ N) (hN : 0 < N) :
    Admissible ((H \ conflictHeads H T) ∪ T) := by
  intro a ha B hB he
  have sub : (H \ conflictHeads H T) ∪ T ⊆ H ∪ T := Finset.union_subset_union_left
    (Finset.sdiff_subset)
  obtain ⟨b,c,_,hbc,haH,hb,hc,_,_,hprod⟩ :=
    localize hH hT (sub ha) (hB.trans (Finset.erase_subset_erase a sub)) he hN
  have hbad : a ∈ conflictHeads H T := Finset.mem_filter.mpr ⟨haH,b,hb,c,hc,hbc,hprod⟩
  rcases Finset.mem_union.mp ha with h | h
  · exact (Finset.mem_sdiff.mp h).2 hbad
  · have := (hH _ haH).2.1
    have := (hT _ h).1
    omega

theorem density_from_counts {N : ℕ} {H T : Finset ℕ} {ρ : ℝ}
    (hH : ∀ n ∈ H, N < 3*n ∧ 2*n < N ∧ Odd n)
    (hT : ∀ n ∈ T, N ≤ 2*n ∧ n ≤ N) (hN : 0 < N)
    (heads : N*ρ/12 ≤ H.card)
    (tops : (N : ℝ)/2 - N*ρ/48 ≤ T.card)
    (loss : ((conflictHeads H T).card : ℝ) ≤ N*ρ/48) :
    ∃ A ⊆ Finset.Icc 1 N, Admissible A ∧ (1/2 + ρ/24)*N ≤ A.card := by
  refine ⟨(H \ conflictHeads H T) ∪ T, ?_, delete_heads hH hT hN, ?_⟩
  · intro n hn
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hn with h | h
    · obtain ⟨_,_,_⟩ := hH _ (Finset.mem_sdiff.mp h).1
      omega
    · obtain ⟨_,_⟩ := hT _ h
      omega
  · have hd : Disjoint (H \ conflictHeads H T) T := by
      refine Finset.disjoint_left.mpr fun n hn ht ↦ ?_
      have := (hH _ (Finset.mem_sdiff.mp hn).1).2.1
      have := (hT _ ht).1
      omega
    have hsub : conflictHeads H T ⊆ H := Finset.filter_subset .. 
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hsub,
      Nat.cast_add, Nat.cast_sub (Finset.card_le_card hsub)]
    linarith

open scoped Classical in
theorem member_le_max {N : ℕ} {A : Finset ℕ} (ha : A ⊆ Finset.Icc 1 N)
    (had : Admissible A) :
    A.card ≤ (((Finset.Icc 1 N).powerset.filter Admissible).image Finset.card).max.unbotD 0 :=
  WithBot.le_unbotD (Finset.le_max (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ha, had⟩)))

theorem refute_of_density {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 N, Admissible A ∧
      (1/2 + δ)*N ≤ A.card) : ¬ (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let admissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ B ⊆ A.erase a, (1 : ℚ) / a ≠ ∑ b ∈ B, (1 : ℚ) / b;
let f (N : ℕ) := (((Finset.Icc 1 N).powerset.filter admissible).image Finset.card).max;
Tendsto (fun N => (((f N).unbotD 0 : ℕ) : ℝ) / N) atTop (𝓝 (1 / 2 : ℝ))
) := by
  classical
  intro hlim
  let m (N : ℕ) := (((Finset.Icc 1 N).powerset.filter Admissible).image Finset.card).max.unbotD 0
  have ht : Tendsto (fun N : ℕ ↦ (m N : ℝ)/N) atTop (𝓝 (1/2 : ℝ)) := by
    convert hlim using 1
    funext n
    dsimp [m, Admissible]
    congr!
    unfold Admissible
    congr!
  have hu := ht.eventually_lt_const (show (1/2 : ℝ) < 1/2 + δ/2 by linarith)
  obtain ⟨N,⟨A,hA,had,hcard⟩,hupper,hpos⟩ := (h.and (hu.and (eventually_gt_atTop 0))).exists
  have hm : (A.card : ℝ) ≤ m N := by exact_mod_cast member_le_max hA had
  have hn : 0 < (N : ℝ) := by exact_mod_cast hpos
  have hlow := (le_div_iff₀ hn).mpr (hcard.trans hm)
  linarith

noncomputable def lowLayer (L N : ℕ) (Kh : ℝ) := roughHeads L N \ irregular N L 0 1.0001 Kh

noncomputable def topLayer (L N : ℕ) (Kt : ℝ) := Icc ((N+1)/2) N \ irregular N L 1 1.16312 Kt

theorem lowLayer_mem {L N n : ℕ} {Kh : ℝ} (hn : n ∈ lowLayer L N Kh) :
    N < 3*n ∧ 2*n < N ∧ Rough (L+1) n ∧ Centered L 1.0001 Kh n := by
  classical
  obtain ⟨hrough,had⟩ := mem_sdiff.mp hn
  obtain ⟨hi,hl⟩ := mem_sdiff.mp hrough
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  have lo : N/3+1 ≤ n := by
    by_contra! he
    exact hl (mem_filter.mpr ⟨mem_range.mpr he,hr⟩)
  have up := mem_range.mp hi
  have npos : n≠0 := by omega
  refine ⟨by omega,by omega,hr,?_⟩
  by_contra h
  exact had (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(rough_source_iff npos).mpr hr,h⟩)

theorem topLayer_mem {L N n : ℕ} {Kt : ℝ} (hN : 0<N) (hn : n∈topLayer L N Kt) :
    N≤2*n ∧ n≤N ∧ Centered L 1.16312 Kt n := by
  classical
  obtain ⟨hr,had⟩ := mem_sdiff.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  refine ⟨by omega,hu,?_⟩
  by_contra h
  exact had (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,(fun _ _ _ ↦ rfl),h⟩)

theorem layer_card {L N : ℕ} {Kh Kt : ℝ}
    (hs : (N:ℝ)*rho L/8 ≤ (roughHeads L N).card)
    (hh : ((irregular N L 0 1.0001 Kh).card:ℝ) ≤ N*rho L/24)
    (ht : ((irregular N L 1 1.16312 Kt).card:ℝ) ≤ N*rho L/48) :
    (N:ℝ)*rho L/12 ≤ (lowLayer L N Kh).card ∧ (N:ℝ)/2 - N*rho L/48 ≤ (topLayer L N Kt).card := by
  classical
  have h (S T : Finset ℕ) : (S.card:ℝ) ≤ (S \ T).card + (T.card:ℝ) := by
    exact_mod_cast (show S.card ≤ (S \ T).card+T.card from
      (card_le_card (show S ⊆ (S \ T) ∪ T by intro n hn; by_cases h : n∈T <;> simp [*])).trans (card_union_le _ _))
  have htop : (N:ℝ) ≤ 2*((Icc ((N+1)/2) N).card:ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : N≤2*(Icc ((N+1)/2) N).card)
  unfold lowLayer topLayer
  constructor
  · linarith only [hs,hh,h (roughHeads L N) (irregular N L 0 1.0001 Kh)]
  · linarith only [htop,ht,h (Icc ((N+1)/2) N) (irregular N L 1 1.16312 Kt)]

noncomputable def tailConstant (A z : ℝ) :=
  meanConstant*Real.exp (z-1)*(1-Real.exp (z-1-A*Real.log z))⁻¹

theorem tailConstant_pos {A z : ℝ} (h : z-1<A*Real.log z) : 0 < tailConstant A z := by
  unfold tailConstant
  have hd : 0 < 1-Real.exp (z-1-A*Real.log z) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr h))
  exact mul_pos (mul_pos meanConstant_pos (Real.exp_pos _)) (inv_pos.mpr hd)

theorem irregular_estimate {L N : ℕ} {z A small K : ℝ} (hL : L≤N) (hN : 2≤N)
    (hb : small ∈ Set.Icc 0 (3/2)) (hA : 0≤A) (hz : 1<z) (hz' : z≤3/2)
    (h : z-1<A*Real.log z) : ((irregular N L small A K).card:ℝ) ≤
      N*tailConstant A z * Real.exp ((small-1)*potential L) * Real.exp (-K*Real.log z) := by
  apply (centered_tail hL hN hb hA hz hz' h).trans_eq
  unfold tailConstant
  rw [Real.exp_add,Real.exp_sub,neg_mul,Real.exp_neg]
  ring

theorem rho_exp (L : ℕ) : Real.exp (-potential L) = rho L := by
  rw [Real.exp_neg,potential,Real.exp_log]
  · rfl
  · exact prod_pos (fun _ hp ↦ localMass_pos (Nat.prime_of_mem_primesBelow hp))

theorem rho_dyadic {l : ℕ} (hl : 1≤l) : 1/((243*Real.log 2)*l) ≤ rho (2^l) := by
  have h₂ : 2≤2^l := Nat.pow_le_pow_right (n:=2) (by decide) hl
  have hp := eulerMass_upper h₂
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hp
  unfold rho
  rw [one_div]
  exact inv_anti₀ (inv_pos.mp (rho_pos (2^l))) (by linarith only [hp])

theorem small_power (C : ℝ) {p δ : ℝ} (hp : p<0) (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^p ≤ δ := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^p) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < -p)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' : Tendsto (fun n : ℕ ↦ C*(n:ℝ)^p) atTop (𝓝 0) := by simpa using ht.const_mul C
  exact (ht'.eventually_lt_const hd).mono fun _ h ↦ h.le

theorem small_power_relative (C : ℝ) {p : ℝ} (hp : p < -1) :
    ∀ᶠ l : ℕ in atTop, C*(l:ℝ)^p ≤ rho (2^l)/96 := by
  let D := 243*Real.log 2
  have hD : 0<D := by dsimp [D]; positivity
  filter_upwards [small_power C (show p+1<0 by linarith) (show 0 < 1/(96*D) by positivity),
    eventually_ge_atTop 1] with l h hl
  have hlp : (0:ℝ)<l := by exact_mod_cast hl
  rw [Real.rpow_add hlp,Real.rpow_one,← mul_assoc] at h
  have hh := (le_div_iff₀ hlp).mpr h
  calc _ ≤ (1/(96*D))/(l:ℝ) := hh
       _ = (1/(D*l))/96 := by ring
       _ ≤ _ := div_le_div_of_nonneg_right (rho_dyadic hl) (by norm_num)

theorem head_threshold {z C : ℝ} (hz : 0<z) :
    ∃ K : ℕ, C*Real.exp (-(K:ℝ)*z) ≤ 1/24 := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-z)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have hh : Tendsto (fun n : ℕ ↦ C * (Real.exp (-z))^n) atTop (𝓝 0) := by simpa using hp.const_mul C
  obtain ⟨K,hK⟩ := (hh.eventually_lt_const (by norm_num : (0:ℝ)<1/24)).exists
  refine ⟨K,?_⟩
  simpa [← Real.exp_nat_mul,neg_mul] using hK.le

noncomputable def topThreshold (l : ℕ) : ℝ := ⌈3.3912*Real.log l⌉₊

theorem top_cost {l : ℕ} (hl : 1≤l) :
    Real.exp (Ledger.v*topThreshold l) ≤ Real.exp Ledger.v * (l:ℝ)^(3.3912*Ledger.v) ∧
    Real.exp (-(topThreshold l)*Real.log 1.34305) ≤ (l:ℝ)^(-(3.3912*Real.log 1.34305)) := by
  have lp : (0:ℝ)<l := by exact_mod_cast hl
  have hlog := Real.log_nonneg (show (1:ℝ)≤l by exact_mod_cast hl)
  have lower : 3.3912*Real.log l ≤ topThreshold l := Nat.le_ceil _
  have upper : topThreshold l ≤ 3.3912*Real.log l+1 := (Nat.ceil_lt_add_one (by positivity)).le
  constructor
  · rw [Real.rpow_def_of_pos lp,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left upper Ledger.vpos.le]
  · rw [Real.rpow_def_of_pos lp,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right lower (Real.log_nonneg (by norm_num : (1:ℝ)≤1.34305))]

set_option maxHeartbeats 800000 in
theorem positive_density :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ N : ℕ in atTop,
      ∃ A ⊆ Finset.Icc 1 N, Admissible A ∧ (1/2+δ)*N ≤ A.card := by
  obtain ⟨zh,zt,zwin,qwin,_⟩ := parameter_window
  have hzh := Real.log_pos (by norm_num : (1:ℝ)<1.0001)
  let Ch := tailConstant 1.0001 1.0001
  let Ct := tailConstant 1.16312 1.34305
  have hCh : 0<Ch := tailConstant_pos zh
  have hCt : 0<Ct := tailConstant_pos zt
  obtain ⟨Kh,hKh⟩ := head_threshold (C:=Ch) hzh
  obtain ⟨B,hB,conf⟩ := Ledger.sum_conflicts
  let Q := 2*B*Real.exp (Ledger.h*Kh)*Real.exp Ledger.v
  have htop := small_power_relative Ct (p:=-(3.3912*Real.log 1.34305)) (by linarith only [zwin])
  have hbudget := small_power_relative Q (p:=3.3912*Ledger.v-2) (by
    dsimp [Ledger.v]; linarith only [qwin])
  obtain ⟨l,hl,htop',hbudget'⟩ := ((eventually_ge_atTop 16384).and (htop.and hbudget)).exists
  have hl1 : 1≤l := by omega
  have lp : (0:ℝ)<l := by exact_mod_cast hl1
  let L := 2^l
  let Kt := topThreshold l
  let Z := 2*B*Real.exp (Ledger.h*Kh+Ledger.v*Kt)
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hrho := rho_pos L
  obtain ⟨qcost,tcost⟩ := top_cost hl1
  have htopcost : Ct*Real.exp (-Kt*Real.log 1.34305) ≤ rho L/96 :=
    (mul_le_mul_of_nonneg_left tcost hCt.le).trans htop'
  have main : Z*(l:ℝ)^(-2:ℝ) ≤ rho L/96 := by
    have h := mul_le_mul_of_nonneg_left qcost
      (show (0:ℝ) ≤ 2*B*Real.exp (Ledger.h*Kh)*(l:ℝ)^(-2:ℝ) by positivity)
    change Q*(l:ℝ)^(3.3912*Ledger.v-2) ≤ _ at hbudget'
    rw [sub_eq_add_neg, Real.rpow_add lp] at hbudget'
    dsimp only [Z,Q,Kt] at *
    rw [Real.exp_add]
    linarith only [h,hbudget']
  have neg : Ledger.H+Ledger.g<0 := by
    have he := Ledger.Elt; dsimp only [Ledger.E] at he; linarith
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    (small_power (Z*(l:ℝ)^(-Ledger.H-2)) neg (show 0<rho L/96 by positivity))
  refine ⟨rho L/24,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (max L (2^k₀))),rough_heads_many L] with N hN rough
  have hN2 : 2≤N := (le_max_left ..).trans hN
  have hN0 : 0<N := by omega
  have hLN : L≤N := (le_max_left ..).trans ((le_max_right ..).trans hN)
  have hkN : 2^k₀ ≤ N := (le_max_right ..).trans ((le_max_right ..).trans hN)
  let k := N.log2+1
  have hk : k₀≤k := (Nat.le_log2 hN0.ne').mpr hkN |>.trans (Nat.le_succ _)
  have hpow : N≤2^k := by
    by_contra! h
    have := (Nat.le_log2 hN0.ne').mpr h.le
    dsimp [k] at this
    omega
  have cap : (2:ℝ)^k ≤ 2*N := by
    have hh : 2^N.log2 ≤ N := (Nat.le_log2 hN0.ne').mp le_rfl
    dsimp only [k]
    rw [pow_succ]
    exact_mod_cast (by omega : 2^N.log2*2 ≤ 2*N)
  let A := lowLayer L N Kh
  let T := topLayer L N Kt
  have ha (n) (hn : n∈A) := lowLayer_mem hn
  have ht (n) (hn : n∈T) := topLayer_mem hN0 hn
  have hedges := conf l k N hl (Nat.succ_pos _) hpow Kh Kt A T ha ht
  have loss : ((conflictHeads A T).card:ℝ) ≤ N*rho L/48 := by
    have hrest := hk₀ k hk
    have scale : B*Real.exp (Ledger.h*Kh+Ledger.v*Kt)*(2:ℝ)^k ≤ N*Z := by
      dsimp only [Z]
      linarith only [mul_le_mul_of_nonneg_left cap
        (show 0 ≤ B*Real.exp (Ledger.h*Kh+Ledger.v*Kt) by positivity)]
    let a := (l:ℝ)^(-2:ℝ)
    let b := (l:ℝ)^(-Ledger.H-2)*(k:ℝ)^(Ledger.H+Ledger.g)
    have hs : Z*(a+b) ≤ rho L/48 := by
      dsimp only [a,b]; linarith only [main,hrest]
    apply hedges.trans
    calc _ ≤ N*Z*(a+b) := mul_le_mul_of_nonneg_right scale (by dsimp [a,b]; positivity)
         _ = N*(Z*(a+b)) := mul_assoc ..
         _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) N)]
  have hh := irregular_estimate (K:=(Kh:ℝ)) hLN hN2 (by norm_num : (0:ℝ) ∈ Set.Icc 0 (3/2))
    (by norm_num : (0:ℝ)≤1.0001) (by norm_num : (1:ℝ)<1.0001) (by norm_num) zh
  have htt := irregular_estimate (K:=Kt) hLN hN2 (by norm_num : (1:ℝ) ∈ Set.Icc 0 (3/2))
    (by norm_num : (0:ℝ)≤1.16312) (by norm_num : (1:ℝ)<1.34305) (by norm_num) zt
  simp only [zero_sub,neg_one_mul,rho_exp] at hh
  simp only [sub_self,zero_mul,Real.exp_zero,mul_one] at htt
  have hhead : ((irregular N L 0 1.0001 Kh).card:ℝ) ≤ N*rho L/24 := by
    change _ ≤ N*Ch*rho L*Real.exp (-(Kh:ℝ)*Real.log 1.0001) at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hKh (show 0 ≤ (N:ℝ)*rho L by positivity)]
  have htopcard : ((irregular N L 1 1.16312 Kt).card:ℝ) ≤ N*rho L/48 := by
    change _ ≤ N*Ct*Real.exp (-Kt*Real.log 1.34305) at htt
    linarith only [htt,mul_le_mul_of_nonneg_left htopcost (Nat.cast_nonneg (α:=ℝ) N),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hrho.le]
  obtain ⟨low,top⟩ := layer_card rough hhead htopcard
  have hL2 : 2<L+1 := by
    have : 2≤L := Nat.pow_le_pow_right (n:=2) (by decide) hl1
    omega
  exact density_from_counts (H:=A) (T:=T) (fun n hn ↦
    ⟨(ha n hn).1,(ha n hn).2.1,(ha n hn).2.2.1.odd hL2⟩)
    (fun n hn ↦ ⟨(ht n hn).1,(ht n hn).2.1⟩) hN0 low top loss

end P301

theorem Conjectures.Cuts.Refutea75f85a2425c65874d8cc3ba : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let admissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ B ⊆ A.erase a, (1 : ℚ) / a ≠ ∑ b ∈ B, (1 : ℚ) / b;
let f (N : ℕ) := (((Finset.Icc 1 N).powerset.filter admissible).image Finset.card).max;
Tendsto (fun N => (((f N).unbotD 0 : ℕ) : ℝ) / N) atTop (𝓝 (1 / 2 : ℝ))
)) := by
  obtain ⟨δ,hδ,h⟩ := P301.positive_density
  exact P301.refute_of_density hδ h
