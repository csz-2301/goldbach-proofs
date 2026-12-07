import Mathlib
import Conjectures.Goldbach.BlueLiouvilleSmallApPower
import Conjectures.Erdos.P971
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset Filter
open ErdosStraus.PrimeEstimates.Mertens
open scoped Topology

noncomputable section
namespace LoglogRough

def modulus (s : Finset ℕ) := ∏ p ∈ s, p

def primesOnly (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

def coeff (N q : ℕ) : ℝ := if N.Coprime q then 1 / (q.totient:ℝ) else 0

def localMass (N : ℕ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - coeff N p)

def residue (N q : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (range (N-1)).filter (fun p => p % q = N % q), a p

def sieved (N : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (range (N-1)).filter (fun p => (N-p).Coprime (modulus s)), a p

theorem mod_pos {s : Finset ℕ} (h : primesOnly s) : 0 < modulus s :=
  Finset.prod_pos fun p hp => (h p hp).pos

theorem mod_le {s u : Finset ℕ} (h : primesOnly s) (hu : u ⊆ s) : modulus u ≤ modulus s :=
  Nat.le_of_dvd (mod_pos h) (prod_dvd_prod_of_subset u s id hu)

theorem coeff_mul {N a b : ℕ} (h : a.Coprime b) : coeff N (a*b) = coeff N a * coeff N b := by
  simp only [coeff, Nat.coprime_mul_iff_right, Nat.totient_mul h, Nat.cast_mul]
  simp only [one_div, mul_inv_rev]
  split_ifs <;> grind

theorem coeff_prod {s : Finset ℕ} (hs : primesOnly s) (N : ℕ) :
    (∏ p ∈ s, coeff N p) = coeff N (modulus s) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff, modulus]
  | @insert p s hp ih =>
    have hc : p.Coprime (modulus s) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes (hs p (mem_insert_self _ _)) (hs q (mem_insert_of_mem hq))).mpr
        (fun e => hp (e.symm ▸ hq))
    rw [prod_insert hp, ih (fun q hq => hs q (mem_insert_of_mem hq)),
      show modulus (insert p s) = p * modulus s from prod_insert hp, coeff_mul hc]

theorem mass_expansion {s : Finset ℕ} (hs : primesOnly s) (N : ℕ) :
    localMass N s = ∑ u ∈ s.powerset, (-1:ℝ)^u.card * coeff N (modulus u) := by
  unfold localMass
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun u hu => ?_
  rw [prod_neg, coeff_prod (s := u) (fun p hp => hs p (mem_powerset.mp hu hp))]

theorem inclusion {s : Finset ℕ} (hs : primesOnly s) (m : ℕ) :
    (if m.Coprime (modulus s) then (1:ℝ) else 0) =
    ∑ u ∈ s.powerset, if modulus u ∣ m then (-1:ℝ)^u.card else 0 := by
  let a := fun p : ℕ => if p ∣ m then (-1:ℝ) else 0
  have hc : m.Coprime (modulus s) ↔ ∀ p ∈ s, ¬ p ∣ m := by
    rw [modulus, Nat.coprime_prod_right_iff]
    exact forall_congr' fun p => forall_congr' fun hp =>
      Nat.coprime_comm.trans (hs p hp).coprime_iff_not_dvd
  calc
    _ = ∏ p ∈ s, (1 + a p) := by
      simp only [hc]
      split_ifs with h
      · exact (prod_eq_one fun p hp => by simp [a, h p hp]).symm
      · push Not at h
        obtain ⟨p,hp,hpm⟩ := h
        exact (prod_eq_zero hp (by simp [a, hpm])).symm
    _ = _ := by
      rw [prod_one_add]
      refine sum_congr rfl fun u hu => ?_
      have hh : modulus u ∣ m ↔ ∀ p ∈ u, p ∣ m := by
        refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem id hp) h, ?_⟩
        exact prod_primes_dvd m fun p hp => (hs p (mem_powerset.mp hu hp)).prime
      simp only [a, prod_ite_zero, prod_const, hh]

theorem sieve_expansion {s : Finset ℕ} (hs : primesOnly s) (N : ℕ) (a : ℕ → ℝ) :
    sieved N s a = ∑ u ∈ s.powerset, (-1:ℝ)^u.card * residue N (modulus u) a := by
  rw [sieved, sum_filter]
  have h (p : ℕ) (hp : p ∈ range (N-1)) :
      (if (N-p).Coprime (modulus s) then a p else 0) =
      ∑ u ∈ s.powerset, (-1:ℝ)^u.card * (if p % modulus u = N % modulus u then a p else 0) := by
    have hle : p ≤ N := by have := mem_range.mp hp; omega
    convert congrArg (fun t => t * a p) (inclusion hs (N-p)) using 1
    · simp [ite_mul]
    · rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      have he : p % modulus u = N % modulus u ↔ modulus u ∣ N-p := Nat.modEq_iff_dvd' hle
      simp [he, mul_ite, ite_mul]
  rw [sum_congr rfl h, sum_comm]
  simp only [residue, sum_filter, mul_sum]


/- The following density estimate adapts the inverse-log argument of RoughFifthMass
   to an arbitrary strict prime cutoff and the reflected residue classes. -/
private lemma local_log_lower {q : ℕ} (hq : 3 ≤ q) :
    -(1/(q:ℝ)) - 10*(1/(q:ℝ)^2) ≤ Real.log (1 - 1/((q:ℝ)-1)) := by
  have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q:ℝ)-1 := by linarith
  have h := (abs_le.mp (abs_log_one_sub_add_le
    (one_div_pos.mpr hpos)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤q-1)))).1
  have hdiff : 1/((q:ℝ)-1) - 1/(q:ℝ) ≤ 2/(q:ℝ)^2 := by
    field_simp
    nlinarith
  have hs : 1/((q:ℝ)-1) ≤ 2/(q:ℝ) := by
    rw [div_le_div_iff₀ hpos (by linarith)]
    linarith
  have hs2 := pow_le_pow_left₀ (one_div_nonneg.mpr hpos.le) hs 2
  ring_nf at hs2 hdiff h ⊢
  linarith

theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ (z : ℝ), 2 ≤ z → ∀ (N : ℕ), Even N →
    ∀ s : Finset ℕ, primesOnly s → (∀ q ∈ s, (q:ℝ) < z) → c / Real.log z ≤ localMass N s := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  let D := mertensSecondConstant + C/Real.log 2 + 10 * (∑' k : ℕ, 1/(k:ℝ)^2)
  refine ⟨Real.exp (-D), Real.exp_pos _, ?_⟩
  intro z hNR N hEven s hs hz
  let T := s.filter fun p => ¬ p ∣ N
  let V := ∏ q ∈ T, (1 - 1/((q:ℝ)-1))
  have hV : localMass N s = V := by
    unfold localMass V T
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    have hpr := hs p hp
    have hc : N.Coprime p ↔ ¬ p ∣ N := Nat.coprime_comm.trans hpr.coprime_iff_not_dvd
    simp only [coeff, hc, Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
    split_ifs <;> simp
  rw [hV]
  have hL : 0 < Real.log z := Real.log_pos (by linarith)
  have hrange (q : ℕ) (hq : q ∈ T) : 3 ≤ q := by
    obtain ⟨hmem,hnd⟩ := mem_filter.mp hq
    have hne : q ≠ 2 := fun e => hnd (e ▸ even_iff_two_dvd.mp hEven)
    have := (hs q hmem).two_le
    omega
  have hsubset : T ⊆ primesUpTo ⌊z⌋₊ := by
    intro q hq
    have hm := (mem_filter.mp hq).1
    exact mem_primesUpTo.mpr ⟨hs q hm, Nat.le_floor (hz q hm).le⟩
  have hpos (q : ℕ) (hq : q ∈ T) : 0 < 1 - 1/((q:ℝ)-1) := by
    have h3 : (3:ℝ) ≤ q := by exact_mod_cast hrange q hq
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod : 0 < V := Finset.prod_pos hpos
  have hlog : Real.log (V) =
      ∑ q ∈ T, Real.log (1 - 1/((q:ℝ)-1)) :=
    Real.log_prod (fun q hq => (hpos q hq).ne')
  have hsum := Finset.sum_le_sum (fun q (hq : q ∈ T) => local_log_lower (hrange q hq))
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← hlog] at hsum
  have hsmall : (∑ q ∈ T, 1/(q:ℝ)) ≤ primeReciprocalSum ⌊z⌋₊ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
  have h2sum : Summable (fun k : ℕ => 1/(k:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsq := h2sum.sum_le_tsum (T) (fun _ _ => by positivity)
  have hM' := (abs_le.mp (hM z hNR)).2
  have hdiv : C/Real.log z ≤ C/Real.log 2 := div_le_div_of_nonneg_left hC.le
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hNR)
  have hb : -D - Real.log (Real.log z) ≤ Real.log (V) := by
    dsimp [D]
    linarith
  have h := Real.exp_le_exp.mpr hb
  rwa [Real.exp_sub, Real.exp_log hL, Real.exp_log hprod] at h

theorem card_le_mod {s : Finset ℕ} (hs : primesOnly s) : s.powerset.card ≤ modulus s := by
  rw [card_powerset, ← prod_const]
  exact Finset.prod_le_prod fun p hp => (hs p hp).two_le

/-- All but a fixed finite set of primes pay for their own factor of two. -/
theorem card_loss : ∃ D : ℝ, 0 < D ∧ ∀ s : Finset ℕ, primesOnly s →
    (s.powerset.card:ℝ) ≤ D * (modulus s:ℝ) ^ (1/2560:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((2:ℝ) ^ (2560:ℝ))
  have hlarge (p : ℕ) (h : B ≤ p) : 2 ≤ (p:ℝ) ^ (1/2560:ℝ) := by
    have h' : (2:ℝ) ^ (2560:ℝ) ≤ (p:ℝ) := hB.le.trans (by exact_mod_cast h)
    have h'' := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0:ℝ) ≤ 1/2560)
    rwa [← Real.rpow_mul (by norm_num), show (2560:ℝ)*(1/2560)=1 by norm_num, Real.rpow_one] at h''
  have big (u : Finset ℕ) (hu : ∀ p ∈ u, B ≤ p) :
      (2:ℝ)^u.card ≤ (modulus u:ℝ) ^ (1/2560:ℝ) := by
    induction u using Finset.induction_on with
    | empty => simp [modulus]
    | @insert p u hp ih =>
      rw [card_insert_of_notMem hp, pow_succ', show modulus (insert p u) = p * modulus u from prod_insert hp,
        Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul (hlarge p (hu p (mem_insert_self _ _)))
        (ih fun q hq => hu q (mem_insert_of_mem hq)) (by positivity) (by positivity)
  refine ⟨2^B, by positivity, ?_⟩
  intro s hs
  let u := s.filter fun p => p < B
  let v := s.filter fun p => ¬ p < B
  have hu : u.card ≤ B := by
    rw [← card_range B]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hv : (2:ℝ)^v.card ≤ (modulus s:ℝ) ^ (1/2560:ℝ) :=
    (big v (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast mod_le hs (show v ⊆ s from filter_subset _ _))
        (by norm_num))
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    show s.card = u.card + v.card from (card_filter_add_card_filter_not (s := s) (fun p => p < B)).symm,
    pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hu) hv (by positivity) (by positivity)


def primes (N : ℕ) := (range (N-1)).filter Nat.Prime

def kept (N : ℕ) (s : Finset ℕ) := (primes N).filter fun p => (N-p).Coprime (modulus s)

def testPrime (p : ℕ) : ℝ := if p.Prime then 1 else 0

def nPrimes (N : ℕ) : ℝ := Nat.primeCounting (N-2)

theorem kept_mass (N : ℕ) (s : Finset ℕ) : sieved N s testPrime = ((kept N s).card:ℝ) := by
  unfold sieved testPrime kept primes
  rw [← sum_filter, filter_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext p
  simp only [mem_filter, and_comm]

theorem mass_error {N : ℕ} {s : Finset ℕ} (hs : primesOnly s) {E : ℝ}
    (h : ∀ q : ℕ, 0 < q → q ≤ modulus s → |residue N q testPrime - nPrimes N * coeff N q| ≤ E) :
    |((kept N s).card:ℝ) - nPrimes N * localMass N s| ≤ (s.powerset.card:ℝ) * E := by
  rw [← kept_mass, sieve_expansion hs, mass_expansion hs, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  have ht : u ⊆ s := mem_powerset.mp hu
  rw [mul_left_comm (nPrimes N), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h _ (mod_pos (fun p hp => hs p (ht hp))) (mod_le hs ht)

theorem primorial_bound {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, primesOnly s →
      (∀ p ∈ s, (p:ℝ) < κ * Real.log (Real.log N)) → (modulus s:ℝ) ≤ Real.log N := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz := (Real.tendsto_log_atTop.comp hl).const_mul_atTop hk
  have ht := Chebyshev.tendsto_theta_div_atTop.eventually_lt_const
    ((lt_div_iff₀ hk).mpr (by linarith) : (1:ℝ) < 1/κ)
  filter_upwards [hl.eventually_ge_atTop 1, hz.eventually_ge_atTop 2, hz.eventually ht] with N hL hZ hpnt
  intro s hs hsz
  let z := κ * Real.log (Real.log N)
  change (1:ℝ) ≤ Real.log N at hL
  change 2 ≤ z at hZ
  change Chebyshev.theta z / z < 1/κ at hpnt
  have hb : Chebyshev.theta z ≤ Real.log (Real.log N) := by
    apply ((div_lt_iff₀ (by linarith : 0 < z)).mp hpnt).le.trans_eq
    unfold z
    field_simp
  have hsub : s ⊆ Nat.primesLE ⌊z⌋₊ :=
    fun p hp => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hsz p hp).le,hs p hp⟩
  apply (Real.log_le_log_iff (by exact_mod_cast mod_pos hs) (by linarith : 0 < Real.log N)).mp
  rw [modulus, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hs p hp).ne_zero)]
  apply le_trans _ hb
  rw [Chebyshev.theta_eq_sum_primesLE]
  exact sum_le_sum_of_subset_of_nonneg hsub fun p h _ =>
    Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le)

theorem residue_count (N q : ℕ) :
    residue N q testPrime =
      (((range (N-1)).filter (fun p => p.Prime ∧ p ≡ N [MOD q])).card:ℝ) := by
  unfold residue testPrime
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext p
  simp only [mem_filter, Nat.ModEq, and_comm]

theorem class_bound {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.log N →
      |residue N q testPrime - nPrimes N * coeff N q| ≤ δ * N / (Real.log N)^3 := by
  obtain ⟨C,hC⟩ := Erdos971.bv_pi 4 (by norm_num)
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 1/4)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop (6:ℕ), hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop ((|C|+1)/δ), tendsto_natCast_atTop_atTop.eventually hg] with N hn hL hc hpow
  intro q hq hqL
  change 1 ≤ Real.log N at hL
  change (|C|+1)/δ ≤ Real.log N at hc
  have hv := (div_le_iff₀ hd).mp hc
  have hN : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hlog : 0 < Real.log N := by linarith
  have h4 : Real.log N ^ (4:ℕ) ≤ (N:ℝ) ^ (1/4:ℝ) := by
    change ‖Real.log N ^ (4:ℝ)‖ ≤ (1:ℝ) * ‖(N:ℝ) ^ (1/4:ℝ)‖ at hpow
    norm_num [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/4:ℝ))] at hpow
    simpa only [abs_of_pos hlog] using hpow
  have hm : (q:ℝ) ≤ (N:ℝ) ^ (1/4:ℝ) := hqL.trans
    ((le_self_pow₀ hL (by decide : (4:ℕ) ≠ 0)).trans h4)
  have hb : (|C|+1)*(N:ℝ)/(Real.log N)^4 ≤ δ*N/(Real.log N)^3 := by
    calc
      _ ≤ (Real.log N * δ)*(N:ℝ)/(Real.log N)^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)
      _ = _ := by field_simp
  rw [residue_count]
  by_cases hu : N.Coprime q
  · let b := fun r : ℕ => if N.Coprime r then N else 1
    have hb' (r : ℕ) : (b r).Coprime r := by
      unfold b
      split_ifs with h
      · exact h
      · exact Nat.coprime_one_left _
    have hsum := hC N hN ((N-2:ℕ):ℝ)
      (by exact_mod_cast (show 2 ≤ N-2 by omega)) (by exact_mod_cast Nat.sub_le N 2) b hb'
    have hqmem : q ∈ Icc 1 ⌊(N:ℝ)^(1/4:ℝ)⌋₊ := mem_Icc.mpr ⟨hq,Nat.le_floor hm⟩
    have hterm := (single_le_sum (f := fun r => |(Erdos971.piAP ((N-2:ℕ):ℝ) r (b r) : ℝ) -
      (Nat.primeCounting ⌊((N-2:ℕ):ℝ)⌋₊:ℝ)/(r.totient:ℝ)|) (fun _ _ => abs_nonneg _) hqmem).trans hsum
    have hbq : b q = N := ite_eq_left hu
    simp only [hbq, Erdos971.piAP, Nat.floor_natCast, show N-2+1=N-1 by omega] at hterm
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hterm
    simp only [coeff, ite_eq_left hu, ← div_eq_mul_one_div, nPrimes]
    exact hterm.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C] : C ≤ |C|+1) (Nat.cast_nonneg N)) (by positivity)).trans hb)
  · have hsub : (range (N-1)).filter (fun p => p.Prime ∧ p ≡ N [MOD q]) ⊆ {Nat.gcd N q} := by
      intro p hp
      obtain ⟨hr,hp,he⟩ := mem_filter.mp hp
      have hpn : p ≤ N := by have := mem_range.mp hr; omega
      have hg := (Nat.gcd_dvd_right N q).trans ((Nat.modEq_iff_dvd' hpn).mp he)
      have hdvd : Nat.gcd N q ∣ p := by
        simpa only [Nat.sub_sub_self hpn] using Nat.dvd_sub (Nat.gcd_dvd_left N q) hg
      exact mem_singleton.mpr (((Nat.dvd_prime hp).mp hdvd).resolve_left hu).symm
    simp only [coeff, ite_eq_right hu, mul_zero, sub_zero, Nat.abs_cast]
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_singleton, Nat.cast_one]
    apply le_trans _ hb
    rw [le_div_iff₀ (by positivity), one_mul]
    have hh : (N:ℝ) ^ (1/4:ℝ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by linarith)
        (by norm_num : (1/4:ℝ) ≤ 1)
    exact h4.trans (hh.trans (le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg C])))

theorem prime_lower {N : ℕ} (hn : 6 ≤ N) :
    (N:ℝ)/2 * Real.log 2 ≤ nPrimes N * Real.log N := by
  have hn' : 4 ≤ N-2 := by omega
  have hpos : (1:ℝ) < ((N-2:ℕ):ℝ) := by exact_mod_cast (show 1 < N-2 by omega)
  have hhalf : (N:ℝ)/2 ≤ ((N-2:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show N ≤ (N-2)*2 by omega)
  have ht := (div_le_iff₀ (Real.log_pos hpos)).mp (Chebyshev.pi_ge_of_four_le hn')
  exact (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans (ht.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le N 2)) (by positivity)))

theorem lower_kept {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let z := κ * Real.log (Real.log N)
      ∀ s : Finset ℕ, primesOnly s → (∀ p ∈ s, (p:ℝ) < z) →
        c*N/(Real.log N * Real.log z) ≤ ((kept N s).card:ℝ) := by
  obtain ⟨c,hc,hm⟩ := mass_lower
  let δ := c * Real.log 2 / 4
  have hd : 0 < δ := by unfold δ; positivity
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  refine ⟨δ, hd, ?_⟩
  filter_upwards [eventually_ge_atTop (6:ℕ), hl.eventually_ge_atTop 1, hll.eventually_ge_atTop (2/κ),
      class_bound hd, primorial_bound hk hk'] with N hn hL hllN ha hprim
  intro hEven z s hs hsz
  change (1:ℝ) ≤ Real.log N at hL
  change 2/κ ≤ Real.log (Real.log N) at hllN
  have hz : 2 ≤ z := by unfold z; rw [mul_comm]; exact (div_le_iff₀ hk).mp hllN
  have hzL : 0 < Real.log z := Real.log_pos (by linarith)
  have hLN : 0 < Real.log N := by linarith
  have hzN : Real.log z ≤ Real.log N := by
    apply (Real.log_le_self (by linarith : 0 ≤ z)).trans
    apply le_trans _ (Real.log_le_self hLN.le)
    exact mul_le_of_le_one_left (Real.log_nonneg hL) hk'.le
  have hQ := hprim s hs hsz
  let E := δ*N/(Real.log N)^3
  have he' := (abs_le.mp (mass_error (N := N) (E := E) hs
    (fun q hq hqs => ha q hq ((Nat.cast_le.mpr hqs).trans hQ)))).1
  have henv : 0 ≤ E := by unfold E; positivity
  have hcount : (s.powerset.card:ℝ) ≤ Real.log N :=
    (Nat.cast_le.mpr (card_le_mod hs)).trans hQ
  have hcost : ((s.powerset.card:ℝ) * E) * (Real.log N * Real.log z) ≤ δ*N := by
    calc
      _ ≤ (Real.log N * E) * (Real.log N * Real.log N) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hcount henv)
          (mul_le_mul_of_nonneg_left hzN hLN.le) (by positivity) (by positivity)
      _ = _ := by unfold E; field_simp
  have hmass := (div_le_iff₀ hzL).mp (hm z hz N hEven s hs hsz)
  have hmain := mul_le_mul_of_nonneg_left hmass
    (by unfold nPrimes; positivity : 0 ≤ nPrimes N * Real.log N)
  have hcN := mul_le_mul_of_nonneg_left (prime_lower hn) hc.le
  have hb := mul_le_mul_of_nonneg_right he' (mul_pos hLN hzL).le
  apply (div_le_iff₀ (mul_pos hLN hzL)).mpr
  unfold δ at hcost ⊢
  linarith only [hcN,hmain,hcost,hb]

def signedPrime (N p : ℕ) : ℝ :=
  if p.Prime then (ArithmeticFunction.liouville (N-p) : ℝ) else 0

theorem signed_eq (N : ℕ) (s : Finset ℕ) :
    sieved N s (signedPrime N) = ∑ p ∈ kept N s, (ArithmeticFunction.liouville (N-p):ℝ) := by
  unfold sieved signedPrime kept primes
  rw [← sum_filter, filter_filter, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, and_comm]

theorem signed_residue (N q : ℕ) :
    residue N q (signedPrime N) =
    ∑ p ∈ (primes N).filter (fun p => p ≤ N-2 ∧ p % q = N % q),
      (ArithmeticFunction.liouville (N-p):ℝ) := by
  unfold residue signedPrime primes
  rw [← sum_filter, filter_filter, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hp,hq,hpr⟩
    exact ⟨hp,hpr,by omega,hq⟩
  · rintro ⟨hp,hpr,_,hq⟩
    exact ⟨hp,hq,hpr⟩

theorem signed_bound {N : ℕ} {s : Finset ℕ} (hs : primesOnly s) {F : ℝ}
    (h : ∀ q : ℕ, 0 < q → q ≤ modulus s → |residue N q (signedPrime N)| ≤ F) :
    |∑ p ∈ kept N s, (ArithmeticFunction.liouville (N-p):ℝ)| ≤ (s.powerset.card:ℝ) * F := by
  rw [← signed_eq, sieve_expansion hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  have ht := mem_powerset.mp hu
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h _ (mod_pos (fun p hp => hs p (ht hp))) (mod_le hs ht)

theorem from_small_ap (hpa : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let P := (Finset.range (N-1)).filter Nat.Prime
    ∀ y q r : ℕ, y ≤ N-2 → 1 ≤ q → (q:ℝ) ≤ Real.log N → r < q →
    |∑ p ∈ P.filter (fun p => p ≤ y ∧ p % q = r), (ArithmeticFunction.liouville (N-p) : ℝ)| ≤ K*N/(Real.log N)^(1+1/1280:ℝ))) : (by
  classical
  exact
    ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let P := (Finset.range (N-1)).filter Nat.Prime
    let z := κ*Real.log (Real.log N)
    let Q : ℕ := ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z), p
    let A := P.filter (fun p => (N-p).Coprime Q)
    |∑ p ∈ A, (ArithmeticFunction.liouville (N-p):ℝ)| ≤ K*N/(Real.log N)^(1+1/2560:ℝ) ∧ c*N/(Real.log N*Real.log z) ≤ (A.card:ℝ)) := by
  classical
  intro κ hk hk'
  obtain ⟨K,hK,m,hm,hap⟩ := hpa
  obtain ⟨D,hD,hcount⟩ := card_loss
  obtain ⟨c,hc,hkeep⟩ := lower_kept hk hk'
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((primorial_bound hk hk').and hkeep)
  refine ⟨D*K,c,mul_pos hD hK,hc,max m n,hm.trans (le_max_left _ _),?_⟩
  intro N hN he P z Q A
  obtain ⟨hQ,hlower⟩ := hn N ((le_max_right _ _).trans hN)
  let s := (range N).filter (fun p : ℕ => p.Prime ∧ (p:ℝ) < z)
  have hs : primesOnly s := fun _ h => (mem_filter.mp h).2.1
  have hsz : ∀ p ∈ s, (p:ℝ) < z := fun _ h => (mem_filter.mp h).2.2
  have hq := hQ s hs hsz
  have hln : 0 < Real.log N := lt_of_lt_of_le (by exact_mod_cast mod_pos hs) hq
  have hN' := (le_max_left _ _).trans hN
  refine ⟨?_,hlower he s hs hsz⟩
  change |∑ p ∈ kept N s, (ArithmeticFunction.liouville (N-p):ℝ)| ≤ _
  have hF (q : ℕ) (hpos : 0 < q) (hle : q ≤ modulus s) :
      |residue N q (signedPrime N)| ≤ K*N/(Real.log N)^(1+1/1280:ℝ) := by
    rw [signed_residue]
    exact hap N hN' he (N-2) q (Nat.mod N q) le_rfl hpos ((Nat.cast_le.mpr hle).trans hq) (Nat.mod_lt _ hpos)
  refine (signed_bound hs hF).trans ?_
  have ht := (hcount s hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/2560)) hD.le)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ K*N/(Real.log N)^(1+1/1280:ℝ))).trans ?_
  rw [show (1+1/1280:ℝ) = 1/2560 + (1+1/2560) by norm_num, Real.rpow_add hln]
  exact le_of_eq (by field_simp)

end LoglogRough
end

theorem Conjectures.Goldbach.BlueLiouvilleLoglogRoughV2 : (by
  classical
  exact
    ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let P := (Finset.range (N-1)).filter Nat.Prime
    let z := κ*Real.log (Real.log N)
    let Q : ℕ := ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z), p
    let A := P.filter (fun p => (N-p).Coprime Q)
    |∑ p ∈ A, (ArithmeticFunction.liouville (N-p):ℝ)| ≤ K*N/(Real.log N)^(1+1/2560:ℝ) ∧ c*N/(Real.log N*Real.log z) ≤ (A.card:ℝ)) := by
  exact LoglogRough.from_small_ap Conjectures.Goldbach.BlueLiouvilleSmallApPower
