import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/- Adapted from CentralSelberg.central_upper and GoldbachSelberg.primePairs_le
   in CentralSieveUpper. We use the sifted set before its prime-pair correction. -/
namespace FifthRootUpper

open Finset Filter OAI.Problem337 CentralSelberg

noncomputable section

def correction (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

lemma correction_eq (n : ℕ) : correction n = singular n := by
  apply Finset.prod_congr rfl
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have hn : (p:ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

lemma main_term (n y : ℕ) (hn0 : 0 < n) (he' : 2 ∣ n) (hy : 2 ≤ y)
    (hlog : Real.log (n:ℝ) ≤ 32 * Real.log ((y:ℝ)+1)) :
    (((n-1:ℕ):ℝ) / GoldbachSelberg.denominator n (primorial y) (y^8)) *
      (Real.log n)^2 ≤ 4096 * (n:ℝ) * singular n := by
  have zpos : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator n (primorial y) (y^8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos n _ he' (squarefree_primorial _) zpos
  have hsing := singular_one_le n
  have hDen : (Real.log n)^2 ≤ 4096 * singular n * D := by
    have hp : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hsq := pow_le_pow_left₀ hp hlog 2
    have hEu := euler_mass n y he' hn0
    have hcut := retained n y he' hy
    change _ ≤ 2 * singular n * mass n y at hEu
    change mass n y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := singular n) (by linarith)]
  have hnle : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  calc
    _ ≤ ((n:ℝ)/D)*(Real.log n)^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnle hD.le) (sq_nonneg _)
    _ ≤ ((n:ℝ)/D)*(4096*singular n*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = _ := by field_simp


open OAI.Problem337.GoldbachSelberg in
lemma sifted (n P y : ℕ) (he : 2 ∣ n) (hP : Squarefree P) (hy : 1 ≤ y) :
    ((PrimePairSieve.siftedPairs n P).card : ℝ) ≤
      ((n-1:ℕ):ℝ) / denominator n P y + (y:ℝ)^2*(1 + Real.log y)^4 := by
  let s := sieve n P he hP
  have h := SelbergOptimal.siftedSum_le_log_error s hy
    (fun a ha b hb => rem_lcm_bound n P he hP a ha b hb)
  have hs : s.siftedSum = ((PrimePairSieve.siftedPairs n P).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hm : s.totalMass = ((n-1:ℕ):ℝ) := by
    simp [s, sieve, PrimePairSieve.imageSieve]
  rw [hs, hm, show SelbergOptimal.normalizer s y = denominator n P y from
      normalizer_eq_denominator n P y he hP] at h
  exact h

lemma cutoff {n y : ℕ} (hy : 2 ≤ y) (hl : 1 ≤ Real.log (n:ℝ))
    (herr : (((y^8:ℕ):ℝ)^2 * (1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log n)^2 ≤ 18*n) :
    y^5 ≤ n := by
  have hlo : 0 ≤ Real.log (↑(y^8:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ y^8 from Nat.one_le_pow _ _ (by omega)))
  have hb : (1:ℝ) ≤ (1+Real.log (y^8:ℕ))^4 := one_le_pow₀ (by linarith)
  have hc : (1:ℝ) ≤ (Real.log (n:ℝ))^2 := one_le_pow₀ hl
  have hp : (y:ℝ)^16 ≤ 18*n := by
    calc
      _ = ((y^8:ℕ):ℝ)^2 := by push_cast; ring
      _ ≤ ((y^8:ℕ):ℝ)^2 * (1+Real.log (y^8:ℕ))^4 := le_mul_of_one_le_right (sq_nonneg _) hb
      _ ≤ _ := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(y:ℝ)))
        ((le_mul_of_one_le_right (by positivity) hc).trans herr)
  have h18 : 18 ≤ y^11 := (show 18 ≤ (2:ℕ)^11 by decide).trans (Nat.pow_le_pow_left hy _)
  have hmul : 18 * y^5 ≤ 18*n := by
    calc
      _ ≤ y^11 * y^5 := Nat.mul_le_mul_right _ h18
      _ = y^16 := (pow_add y 11 5).symm
      _ ≤ _ := by exact_mod_cast hp
  omega

lemma survives {n y p : ℕ} (hy : 2 ≤ y) (hcut : y^5 ≤ n)
    (hp : p.Prime) (hp1 : n < 3*p) (hp2 : 3*p < 2*n)
    (_hm : 1 < n-p) (hf : n < (n-p).minFac^5) :
    p ∈ PrimePairSieve.siftedPairs n (primorial y) := by
  have h3 : 3 * y ≤ n := by
    have h3' : 3 ≤ y^4 := (show 3 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_left hy _)
    calc
      _ ≤ y^4 * y := Nat.mul_le_mul_right _ h3'
      _ = y^5 := (pow_succ _ _).symm
      _ ≤ _ := hcut
  have hsmall (r : ℕ) (hr : r.Prime) (hd : r ∣ primorial y) : r ≤ y := by
    have hh := Nat.mem_primeFactors.mpr ⟨hr, hd, primorial_ne_zero _⟩
    rw [primeFactors_primorial] at hh
    exact (Nat.mem_primesLE.mp hh).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, by omega⟩, ?_⟩
  refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm ?_
  · have := hsmall _ hp hd
    omega
  · refine Nat.coprime_of_dvd ?_
    intro r hr hd hn
    have hr' := (Nat.minFac_le_of_dvd hr.two_le hn).trans (hsmall r hr hd)
    exact hf.not_ge ((Nat.pow_le_pow_left hr' 5).trans hcut)

end
end FifthRootUpper

open FifthRootUpper CentralSelberg Finset Filter OAI.Problem337 in
theorem Conjectures.Goldbach.BlueRoughFifthUpperMass : (by
  classical
  exact
    let D := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    (C.card:ℝ) ≤ K*D N*N/(Real.log N)^2) := by
  classical
  intro D
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨X, hX⟩ := eventually_atTop.mp (scales.and hl)
  refine ⟨4114, by norm_num, max X 4, le_max_right _ _, ?_⟩
  intro n hn he C
  obtain ⟨⟨y, hy, hlog, herr⟩, hl'⟩ := hX n ((le_max_left ..).trans hn)
  change 1 ≤ Real.log (n:ℝ) at hl'
  have hn4 : 4 ≤ n := (le_max_right ..).trans hn
  have he' := even_iff_two_dvd.mp he
  have hcut := cutoff hy hl' herr
  have hsub : C ⊆ PrimePairSieve.siftedPairs n (primorial y) := by
    intro p hp
    obtain ⟨_,h,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hp
    exact survives hy hcut h h₁ h₂ h₃ h₄
  have hC : (C.card:ℝ) ≤ (PrimePairSieve.siftedPairs n (primorial y)).card :=
    Nat.cast_le.mpr (card_le_card hsub)
  have hs := sifted n (primorial y) (y^8) he' (squarefree_primorial _) (Nat.one_le_pow _ _ (by omega))
  have ht := mul_le_mul_of_nonneg_right (hC.trans hs) (sq_nonneg (Real.log n))
  have ha := main_term n y (by omega) he' hy hlog
  have hb := mul_le_mul_of_nonneg_left (singular_one_le n) (Nat.cast_nonneg (α:=ℝ) n)
  change _ ≤ 4114 * correction n * n / (Real.log n)^2
  rw [correction_eq, le_div_iff₀ (by positivity)]
  have hx : 0 ≤ 2 * (y:ℝ) * (Real.log n)^2 := by positivity
  nlinarith only [ht, ha, hb, hx, herr]
