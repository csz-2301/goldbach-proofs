import Mathlib
import Conjectures.Goldbach.ShiftedPrimeSquareLayers
import Conjectures.Erdos.P12
namespace LiouBT
open Erdos12Proof
open scoped Classical
private theorem euler {d : ℕ} (hd : 0 < d) :
    primeSieveEulerCost d.primeFactors ≤ 2 * Real.sqrt d := by
  let S := d.primeFactors.erase 2
  have hs : primeSieveEulerCost S ^ 2 ≤ (d : ℝ) := by
    unfold primeSieveEulerCost
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ S, (p : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        intro p hp
        obtain ⟨hne, hpf⟩ := Finset.mem_erase.mp hp
        have h2 := (Nat.prime_of_mem_primeFactors hpf).two_le
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        have hw : 0 < sieveLocalWeight p :=
          sieveLocalWeight_pos (Nat.prime_of_mem_primeFactors hpf).one_lt
        have hhalf : sieveLocalWeight p ≤ 1 / 2 := by
          unfold sieveLocalWeight
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        nlinarith
      _ ≤ d := by
        have hdv : ∏ p ∈ S, p ∣ d :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)) d.prod_primeFactors_dvd
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hd hdv
  have hs' : primeSieveEulerCost S ≤ Real.sqrt d :=
    (Real.le_sqrt_of_sq_le hs)
  by_cases h2 : 2 ∈ d.primeFactors
  · have h : primeSieveEulerCost d.primeFactors = 2 * primeSieveEulerCost S := by
      unfold primeSieveEulerCost
      rw [← Finset.mul_prod_erase _ _ h2]
      norm_num [S, sieveLocalWeight]
    rw [h]
    linarith
  · rw [show S = d.primeFactors from Finset.erase_eq_of_notMem h2] at hs'
    linarith [Real.sqrt_nonneg (d : ℝ)]

-- The progression sieve and its constants come from Erdos12Proof (P12).
-- Here the modulus need not be squarefree, and the interval starts at zero.
private theorem high {x : ℝ} {d : ℕ} (hd : 0 < d)
    (hD : roughSieveThreshold ≤ Real.sqrt x)
    (hDN : Real.sqrt x ≤ x / (d : ℝ)^2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, d ^ 2 ∣ p + 2)
    (hint : ∀ p ∈ P, Real.sqrt x < p ∧ (p : ℝ) ≤ x) :
    (P.card : ℝ) ≤ progressionPrimeCountConstant * (x / (d : ℝ)^2) *
      primeSieveEulerCost d.primeFactors / Real.log (Real.sqrt x) := by
  let N : ℝ := x / (d : ℝ)^2
  let D := Real.sqrt x
  let R := d.primeFactors
  let z := restrictionSieveLevel D N
  have hR : ∀ p ∈ R, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hD0 : 0 < D := roughSieveThreshold_pos.trans_le hD
  have hN : 0 < N := hD0.trans_le hDN
  have hlogs := roughSieveThreshold_log hD
  have hlog : 0 < Real.log D := by dsimp only [D]; linarith [hlogs.1]
  obtain ⟨hz, _, hzN, _⟩ := restrictionSieveLevel_properties D N hD0 hDN hlogs.1
  let m : progressionSievePrimes D R → ℕ := fun p => p.val
  have hprime : ∀ i, (m i).Prime := fun p => (progressionSievePrimes_properties hD0.le R p.property).1
  have hm : ∀ i, 25 ≤ m i := fun p => (progressionSievePrimes_properties hD0.le R p.property).2.1
  have hcop : ∀ i j, i ≠ j → (m i).Coprime (m j) := by
    intro p q hpq
    exact (Nat.coprime_primes (hprime p) (hprime q)).mpr (fun h => hpq (Subtype.ext h))
  have hndiv : ∀ i, ¬m i ∣ d ^ 2 := by
    intro i h
    exact (progressionSievePrimes_properties hD0.le R i.property).2.2.2
      (Nat.mem_primeFactors.mpr ⟨hprime i, (hprime i).dvd_of_dvd_pow h, hd.ne'⟩)
  obtain ⟨a,ha⟩ : ∃ a : ℕ, ∀ p ∈ P, p % (d ^ 2) = a := by
    by_cases h : P.Nonempty
    · obtain ⟨q,hq⟩ := h
      refine ⟨q % (d ^ 2), fun p hp => Nat.ModEq.add_right_cancel' 2 ?_⟩
      exact (Nat.modEq_zero_iff_dvd.mpr (hdiv p hp)).trans
        (Nat.modEq_zero_iff_dvd.mpr (hdiv q hq)).symm
    · exact ⟨0, fun p hp => (h ⟨p,hp⟩).elim⟩
  have hinterval : ∀ n ∈ progressionQuotients P (d^2),
      (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 0 + N := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    simp only [Int.cast_natCast, zero_add]
    refine ⟨by positivity, (le_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mpr ?_⟩
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self p (d^2)) (hint p hp).2
  have hvalues : ∀ n ∈ progressionQuotients P (d^2), ∀ i,
      (((a : ℤ) + ((d^2 : ℕ) : ℤ) * n : ℤ) : ZMod (m i)) ≠ 0 := by
    intro n hn i
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    have hpid : a + d^2 * (p / d^2) = p := by rw [← ha p hp, Nat.mod_add_div]
    have hpi : (a : ℤ) + ((d^2 : ℕ) : ℤ) * ((p / d^2 : ℕ) : ℤ) = p := by exact_mod_cast hpid
    rw [hpi, Int.cast_natCast]
    intro hzero
    have heq := (Nat.prime_dvd_prime_iff_eq (hprime i) (hP p hp)).mp
      ((ZMod.natCast_eq_zero_iff p (m i)).mp hzero)
    have hle : (m i : ℝ) ≤ D := (progressionSievePrimes_properties hD0.le R i.property).2.2.1
    rw [heq] at hle
    exact (hint p hp).1.not_ge hle
  have hraw := affine_sifted_cardinality m hprime hm hcop a (d^2 : ℕ)
    (fun i hdiv' => hndiv i (Int.natCast_dvd_natCast.mp hdiv'))
    (progressionQuotients P (d^2)) N z 0 hz hzN hinterval hvalues
  rw [progressionQuotients_card P a (d^2) ha] at hraw
  have hmass : ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) ≤ sieveMass m z := by
    change _ ≤ sieveMass (fun p : progressionSievePrimes D R => (p : ℕ)) z
    rw [finitePrimeSieveMass_eq]
    exact progression_sieve_mass_lower D N hD hDN R hR
  have hden : 0 < ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) := by
    exact div_pos (mul_pos (div_pos fullSieveDensityConstant_pos (by norm_num)) hlog)
      (mul_pos smallPrimeSieveCost_pos (primeSieveEulerCost_pos R hR))
  calc
    _ ≤ 2 * translatedSieveCardinalityConstant * N / sieveMass m z := hraw
    _ ≤ 2 * translatedSieveCardinalityConstant * N /
        (((fullSieveDensityConstant / 8) * Real.log D) /
          (smallPrimeSieveCost * primeSieveEulerCost R)) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) translatedSieveCardinalityConstant_pos.le) hN.le) hden hmass
    _ = _ := by
      unfold progressionPrimeCountConstant
      dsimp only [D, N, R]
      rw [div_div_eq_mul_div]
      ring

theorem bound : ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x d : ℕ, x₀ ≤ x → 0 < d → d ^ 8 ≤ x →
    ((((Finset.Icc 1 x).filter Nat.Prime).filter (fun p => d ^ 2 ∣ p + 2)).card : ℝ) ≤
      C * ((x : ℝ) / Real.log x) * (1 / (d : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨x₀,hx₀⟩ := exists_nat_gt (roughSieveThreshold ^ 2)
  have hC := progressionPrimeCountConstant_pos
  refine ⟨4 + 4 * progressionPrimeCountConstant, by positivity, x₀, ?_⟩
  intro x d hx hd hdx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (pow_pos hd 8).trans_le hdx
  have hD : roughSieveThreshold ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (hx₀.le.trans (by exact_mod_cast hx))
  have hlog : 0 < Real.log (x : ℝ) := by
    have hl := (roughSieveThreshold_log hD).1
    rw [Real.log_sqrt hx0.le] at hl
    linarith
  have h4 : (d : ℝ)^4 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hdx
  have h2 : (d : ℝ)^2 ≤ Real.sqrt x := (pow_le_pow_right₀ hd1 (by decide : 2 ≤ 4)).trans h4
  have hDN : Real.sqrt x ≤ x / (d : ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mpr
    exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
  let P := ((Finset.Icc 1 x).filter Nat.Prime).filter (fun p => d ^ 2 ∣ p + 2)
  let A := P.filter (fun p : ℕ => Real.sqrt x < p)
  let B := P.filter (fun p : ℕ => ¬ Real.sqrt x < p)
  have hA := high hd hD hDN A
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2)
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    (fun p hp => by
      obtain ⟨hp',hlt⟩ := Finset.mem_filter.mp hp
      exact ⟨hlt, by exact_mod_cast (Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1).2⟩)
  have hB : (B.card : ℝ) ≤ Real.sqrt x := by
    have hsub : B ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro p hp
      obtain ⟨hp',hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1).1,
        Nat.le_floor (le_of_not_gt hle)⟩
    have hc : B.card ≤ ⌊Real.sqrt x⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have heq : (d : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt d * d := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hd0.ne', Real.sqrt_eq_rpow]
  rw [heq]
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hsb : Real.sqrt x ≤ 4 * ((x : ℝ) / Real.log x) * (1 / (Real.sqrt d * d)) := by
    have hq : (d : ℝ)^2 ≤ Real.sqrt (Real.sqrt x) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact h4
    have hsd' : Real.sqrt d ≤ (d : ℝ) := (Real.sqrt_le_left hd0.le).mpr (by nlinarith)
    have hq' : Real.sqrt d * d ≤ Real.sqrt (Real.sqrt x) :=
      (mul_le_mul_of_nonneg_right hsd' hd0.le).trans (by rwa [← sq])
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx0))
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx0.le] at hl
    have hl' : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith
    have hm := mul_le_mul hl' hq' (by positivity) (by positivity)
    have hm' : Real.log x * (Real.sqrt d * d) ≤ 4 * Real.sqrt x := by
      simpa only [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)] using hm
    have hh := mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg (x : ℝ))
    rw [mul_left_comm _ 4, Real.mul_self_sqrt hx0.le] at hh
    field_simp
    nlinarith only [hh]
  have hsa : (A.card : ℝ) ≤ 4 * progressionPrimeCountConstant * ((x : ℝ) / Real.log x) *
      (1 / (Real.sqrt d * d)) := by
    rw [Real.log_sqrt hx0.le] at hA
    refine hA.trans ?_
    calc
      _ ≤ progressionPrimeCountConstant * (x / (d : ℝ)^2) * (2 * Real.sqrt d) /
          (Real.log x / 2) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (euler hd) (by positivity))
          (by positivity)
      _ = _ := by
        field_simp
        nlinarith only [Real.sq_sqrt hd0.le]
  have hcard : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not (fun p : ℕ => Real.sqrt x < p)
  change (P.card : ℝ) ≤ _
  rw [← hcard, Nat.cast_add]
  linarith only [hsa, hB.trans hsb]
end LiouBT

namespace KingMiddle

theorem bound : ∀ ε : ℝ, 0 < ε → ∃ D N : ℕ, ∀ x : ℕ, N ≤ x →
    (∑ d ∈ (Finset.Icc 1 (x+2)).filter (fun d => D < d ∧ d^8 ≤ x),
      ((((Finset.Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ)) ≤
        ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, x₀, hBT⟩ := LiouBT.bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Summable (fun d : ℕ => 1 / (d : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (ε * Real.log 2 / C)
    (div_pos (mul_pos hε hlog2) hC)
  refine ⟨s.sup id, max x₀ 4, ?_⟩
  intro x hx
  have hx₀ := (max_le_iff.mp hx).1
  have hx4 := (max_le_iff.mp hx).2
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let S := (Finset.Icc 1 (x+2)).filter (fun d => s.sup id < d ∧ d^8 ≤ x)
  have hdisj : Disjoint S s := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hds
    exact (not_lt_of_ge (show d ≤ s.sup id from Finset.le_sup (f := id) hds))
      (Finset.mem_filter.mp hd).2.1
  have htail : (∑ d ∈ S, 1 / (d : ℝ) ^ (3 / 2 : ℝ)) ≤ ε * Real.log 2 / C := by
    have hh := hs' S hdisj
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh.le
  have hid : ((Finset.Icc 1 x).filter Nat.Prime).card = Nat.primeCounting x := by
    rw [show Finset.Icc 1 x = Finset.Ioc 0 x by ext; simp; omega,
      ← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ ∑ d ∈ S, C * ((x : ℝ) / Real.log x) * (1 / (d : ℝ) ^ (3 / 2 : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro d hd
      obtain ⟨hdI, _, hpow⟩ := Finset.mem_filter.mp hd
      exact hBT x d hx₀ (Finset.mem_Icc.mp hdI).1 hpow
    _ = C * ((x : ℝ) / Real.log x) * (∑ d ∈ S, 1 / (d : ℝ) ^ (3 / 2 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ C * ((x : ℝ) / Real.log x) * (ε * Real.log 2 / C) :=
      mul_le_mul_of_nonneg_left htail (mul_nonneg hC.le (div_nonneg (Nat.cast_nonneg x) hlog.le))
    _ = ε * ((x : ℝ) * Real.log 2 / Real.log x) := by
      field_simp
    _ ≤ _ := by
      rw [hid]
      exact mul_le_mul_of_nonneg_left (Chebyshev.pi_ge_of_four_le hx4) hε.le

end KingMiddle
namespace KingLarge
open Finset

private theorem single (x d : ℕ) (hd : 1 ≤ d) :
    ((((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ) ≤
      - (2 * ((x : ℝ) + 2)) / ((d + 1 : ℕ) : ℝ) - - (2 * ((x : ℝ) + 2)) / d := by
  have hp : 0 < d ^ 2 := by positivity
  have hsub : (((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)) ⊆
      (Icc 1 ((x+2)/d^2)).image (fun k => d^2*k-2) := by
    intro p h
    obtain ⟨h, ⟨k,hk⟩⟩ := mem_filter.mp h
    have hpx := (mem_Icc.mp (mem_filter.mp h).1).2
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩
    · by_contra! hk0
      have : k = 0 := by omega
      simp [this] at hk
    · rw [Nat.le_div_iff_mul_le hp, mul_comm, ← hk]
      omega
  have hc := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hmul := (Nat.le_div_iff_mul_le hp).mp hc
  have hm : ((((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ) *
      (d : ℝ)^2 ≤ (x : ℝ)+2 := by exact_mod_cast hmul
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  refine ((le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ)^2)).mpr hm).trans ?_
  push_cast
  field_simp
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + 2 by positivity) (sub_nonneg.mpr hd1)]

private theorem tail (x k : ℕ) (hk : 1 ≤ k) (hkx : k ≤ x + 2) :
    (∑ d ∈ Icc k (x+2), ((((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ)) ≤
    2 * ((x : ℝ)+2) / k := by
  refine (sum_le_sum (s := Icc k (x+2)) (fun d hd =>
    single x d (hk.trans (mem_Icc.mp hd).1))).trans ?_
  rw [sum_Icc_sub hkx (fun d : ℕ => - (2 * ((x : ℝ) + 2)) / d), neg_div, neg_div]
  have hu : (0 : ℝ) ≤ 2 * ((x : ℝ) + 2) / ((x + 2 + 1 : ℕ) : ℝ) := by positivity
  linarith

private theorem finish (ε c : ℝ) (he : 0 < ε) (N : ℕ)
    (L : ℕ → ℝ)
    (hlow : ∀ x : ℕ, 4 ≤ x → (x : ℝ)*c ≤ (((Icc 1 x).filter Nat.Prime).card : ℝ)*L x)
    (hpos : ∀ x : ℕ, 4 ≤ x → 0 < L x)
    (hup : ∀ x k : ℕ, 4 ≤ x → N ≤ k → x < k^8 → L x ≤ ε*c/4 * k) :
    ∃ M : ℕ, ∀ x : ℕ, M ≤ x →
      (∑ d ∈ (Icc 1 (x+2)).filter (fun d => x < d^8),
        ((((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ)) ≤
        ε * (((Icc 1 x).filter Nat.Prime).card : ℝ) := by
  refine ⟨max 4 (N^8), fun x hx => ?_⟩
  obtain ⟨hx4, hN⟩ := max_le_iff.mp hx
  let S := (Icc 1 (x+2)).filter (fun d => x < d^8)
  by_cases hs : S.Nonempty
  · let k := S.min' hs
    have hk : k ∈ S := S.min'_mem hs
    obtain ⟨hmem, hpow⟩ := mem_filter.mp hk
    obtain ⟨hk1,hkx⟩ := mem_Icc.mp hmem
    have hNk : N ≤ k := by
      by_contra! ht
      exact (not_lt_of_ge ((Nat.pow_le_pow_left ht.le 8).trans hN)) hpow
    have hsub : S ⊆ Icc k (x+2) := fun d hd =>
      mem_Icc.mpr ⟨S.min'_le d hd, (mem_Icc.mp (mem_filter.mp hd).1).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => Nat.cast_nonneg _)).trans
      ((tail x k hk1 hkx).trans ?_)
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk1
    have hxR : (4 : ℝ) ≤ x := by exact_mod_cast hx4
    have hl := hpos x hx4
    apply (div_le_iff₀ hk0).mpr
    apply le_of_mul_le_mul_right _ hl
    calc
      _ ≤ 4 * (x : ℝ) * L x := mul_le_mul_of_nonneg_right (by linarith) hl.le
      _ ≤ 4 * (x : ℝ) * (ε*c/4 * k) :=
        mul_le_mul_of_nonneg_left (hup x k hx4 hNk hpow) (by positivity)
      _ = ε * k * ((x : ℝ)*c) := by ring
      _ ≤ ε * k * ((((Icc 1 x).filter Nat.Prime).card : ℝ)*L x) :=
        mul_le_mul_of_nonneg_left (hlow x hx4) (by positivity)
      _ = _ := by ring
  · rw [show (Icc 1 (x+2)).filter (fun d => x < d^8) = ∅ from not_nonempty_iff_eq_empty.mp hs,
      sum_empty]
    positivity

open Filter

theorem bound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    (∑ d ∈ (Finset.Icc 1 (x+2)).filter (fun d => x < d^8),
      ((((Finset.Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ)) ≤
      ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) := by
  intro ε he
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := (Real.isLittleO_log_id_atTop.bound
    (show 0 < ε * Real.log 2 / 32 by positivity)).filter_mono
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  have hpos : ∀ x : ℕ, 4 ≤ x → 0 < Real.log (x : ℝ) :=
    fun x hx => Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  refine finish ε (Real.log 2) he N (fun n => Real.log (n : ℝ)) ?_ hpos ?_
  · intro x hx
    have hid : ((Finset.Icc 1 x).filter Nat.Prime).card = Nat.primeCounting x := by
      rw [show Finset.Icc 1 x = Finset.Ioc 0 x by ext; simp; omega,
        ← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting]
    rw [hid]
    exact (div_le_iff₀ (hpos x hx)).mp (Chebyshev.pi_ge_of_four_le hx)
  · intro x k hx hNk hk
    have h := hN k hNk
    change ‖Real.log (k : ℝ)‖ ≤ ε * Real.log 2 / 32 * ‖(k : ℝ)‖ at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at h
    have hl := Real.log_le_log (show (0 : ℝ) < x by positivity)
      (show (x : ℝ) ≤ (k : ℝ)^8 by exact_mod_cast hk.le)
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [le_trans (le_abs_self (Real.log (k : ℝ))) h]

end KingLarge

open ArithmeticFunction in
theorem liouville_eq_moebius_sq_sum (n : ℕ) :
    ArithmeticFunction.liouville n =
      ∑ d ∈ n.divisors with d ^ 2 ∣ n, ArithmeticFunction.moebius (n / d ^ 2) := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree n
  have hb : b ≠ 0 := by
    intro h
    apply hn
    rw [← hab, h]
    simp
  have hb₂ : b ^ 2 ∣ n := ⟨a, hab.symm⟩
  have hmem : b ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self b two_ne_zero).trans hb₂, hn⟩, hb₂⟩
  rw [Finset.sum_eq_single_of_mem b hmem]
  · rw [← hab, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hb) _),
        liouville_apply_mul, moebius_apply_of_squarefree ha, liouville_apply ha.ne_zero]
    have hsq : liouville (b ^ 2) = 1 := by
      rw [sq, liouville_apply_mul, liouville_apply hb, ← sq, ← pow_mul, mul_comm,
        pow_mul, neg_one_sq, one_pow]
    rw [hsq, one_mul]
  · intro d hd hdb
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    have hd₂ := (Finset.mem_filter.mp hd).2
    have hd₀ : d ≠ 0 := fun h => hn (by rw [h, zero_pow two_ne_zero, zero_dvd_iff] at hd₂; exact hd₂)
    apply hdb
    apply Nat.eq_of_factorization_eq hd₀ hb
    intro p
    have heq := congrArg (fun k : ℕ => k.factorization p)
      ((Nat.mul_div_cancel' hd₂).trans hab.symm)
    simp only [Nat.factorization_mul (pow_ne_zero 2 hd₀) hs.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 hb) ha.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heq
    have h1 := ha.natFactorization_le_one p
    have h2 := hs.natFactorization_le_one p
    omega
namespace KingShift
open Finset ArithmeticFunction Filter

noncomputable def layer (x d : ℕ) : ℝ :=
  ∑ p ∈ ((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2),
    (moebius ((p+2)/d^2) : ℝ)

theorem decompose (x : ℕ) :
    (∑ p ∈ (Icc 1 x).filter Nat.Prime, (liouville (p+2) : ℝ)) =
      ∑ d ∈ Icc 1 (x+2), layer x d := by
  unfold layer
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  by_cases h : p.Prime
  · have hpx := (mem_Icc.mp hp).2
    have he : ((p+2).divisors.filter (fun d => d^2 ∣ p+2)) =
        (Icc 1 (x+2)).filter (fun d => d^2 ∣ p+2) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hd,_⟩,hd'⟩
        have h1 := Nat.pos_of_dvd_of_pos hd (by omega)
        have h2 := Nat.le_of_dvd (by omega : 0 < p+2) hd
        exact ⟨⟨h1, by omega⟩,hd'⟩
      · rintro ⟨_,hd⟩
        exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hd, by omega⟩, hd⟩
    rw [ite_eq_left h, liouville_eq_moebius_sq_sum, he, Int.cast_sum, sum_filter]
    simp [h]
  · simp [h]

theorem bound (x d : ℕ) :
    |layer x d| ≤ ((((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2)).card : ℝ) := by
  unfold layer
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp)
  intro p _
  exact_mod_cast (abs_moebius_le_one (n := (p+2)/d^2))

theorem fixed (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → |layer x d| ≤ ε * (((Icc 1 x).filter Nat.Prime).card : ℝ) := by
  by_cases ho : Odd d
  · exact Conjectures.Goldbach.ShiftedPrimeSquareLayers d ho ε he
  have hd : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop k))
  refine ⟨N,fun x hx => (bound x d).trans ?_⟩
  have hs : ((Icc 1 x).filter Nat.Prime).filter (fun p => d^2 ∣ p+2) ⊆ {2} := by
    intro p hp
    obtain ⟨hp,hdiv⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hp).2
    have htwo : 2 ∣ p+2 := hd.trans ((dvd_pow_self d two_ne_zero).trans hdiv)
    rw [mem_singleton]
    rcases hpr.eq_two_or_odd with r|r
    · exact r
    · omega
  have hkx : k ≤ ((Icc 1 x).filter Nat.Prime).card := by
    rw [show Icc 1 x = Ioc 0 x by ext; simp; omega,
      ← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting]
    exact hN x hx
  have hc := card_le_card hs
  rw [card_singleton] at hc
  refine le_trans (b := (1:ℝ)) (by exact_mod_cast hc) ?_
  rw [mul_comm]
  exact (div_le_iff₀ he).mp (hk.le.trans (by exact_mod_cast hkx))

theorem finite (S : Finset ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      (∑ d ∈ S, |layer x d|) ≤ ε * (((Icc 1 x).filter Nat.Prime).card : ℝ) := by
  induction S using Finset.induction_on generalizing ε with
  | empty => exact ⟨0,fun x _ => by rw [sum_empty]; positivity⟩
  | @insert d S hd ih =>
    obtain ⟨N,hN⟩ := fixed d (ε/2) (by positivity)
    obtain ⟨M,hM⟩ := ih (ε/2) (by positivity)
    refine ⟨max N M, fun x hx => ?_⟩
    rw [sum_insert hd]
    exact (add_le_add (hN x (by omega)) (hM x (by omega))).trans (by rw [← add_mul,add_halves])

end KingShift
open KingShift Finset in
theorem Conjectures.Goldbach.LiouvilleShiftedPrimes : (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    |∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (ArithmeticFunction.liouville (p + 2) : ℝ)| ≤ ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ)) := by
  intro ε he
  have ht : 0 < ε / 3 := by positivity
  obtain ⟨D,N,hN⟩ := KingMiddle.bound _ ht
  obtain ⟨M,hM⟩ := KingLarge.bound _ ht
  obtain ⟨K,hK⟩ := KingShift.finite (Icc 1 D) _ ht
  refine ⟨max K (max N M), fun x hx => ?_⟩
  rw [KingShift.decompose]
  let A := Icc 1 (x+2)
  let B := A.filter (fun d => d^8 ≤ x)
  let P := (Icc 1 x).filter Nat.Prime
  have h1 : (∑ d ∈ B.filter (fun d => d ≤ D), |layer x d|) ≤ ε/3 * (P.card : ℝ) := by
    refine le_trans ?_ (hK x (by omega))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro d hd
    obtain ⟨hd',hdD⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd').1).1,hdD⟩
  have h2 : (∑ d ∈ B.filter (fun d => ¬ d ≤ D), |layer x d|) ≤ ε/3 * (P.card : ℝ) := by
    have heq : B.filter (fun d => ¬ d ≤ D) = A.filter (fun d => D < d ∧ d^8 ≤ x) := by
      ext d
      simp only [B, mem_filter,not_le]
      tauto
    rw [heq]
    exact (sum_le_sum (fun d _ => KingShift.bound x d)).trans (hN x (by omega))
  have h3 : (∑ d ∈ A.filter (fun d => ¬ d^8 ≤ x), |layer x d|) ≤ ε/3 * (P.card : ℝ) := by
    simp only [not_le]
    exact (sum_le_sum (fun d _ => KingShift.bound x d)).trans (hM x (by omega))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not A (fun d => d^8 ≤ x),
      ← sum_filter_add_sum_filter_not B (fun d => d ≤ D)]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  change _ ≤ ε * (P.card : ℝ)
  exact le_of_eq (by ring)
