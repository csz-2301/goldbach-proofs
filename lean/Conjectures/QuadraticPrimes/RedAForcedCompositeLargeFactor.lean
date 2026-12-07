import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline

/-!
# Red-A Forced Composite Large Prime Factor

Proves `Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor`:
for all sufficiently large `X`, and uniformly for all `1 ≤ d ≤ log (2 + X)` and
`r < d^2` with `d^2 ∣ r^2 + 1`, there exist an odd integer `n ∈ (X, 2 * X]` with
`n % d^2 = r` and a prime `p ∣ n^2 + 1` satisfying `n^1323 < p^1000`.

## Attribution
Builds directly on the Merikoski / Deshouillers-Iwaniec-Friedlander sieve and
automorphic spectral-large-sieve framework in `Conjectures.QuadraticPrimes.LpfBaseline`
(including its verified numerical recursive switching certificate
`recursive_grid_sum_unscaled`), extending the Chebyshev identity, Type I
automorphic dispersion (via Mobius inversion over divisors of `d`), Type II
bilinear dispersion (via residue-class CRT restriction and Cauchy-Schwarz majorization),
and abstract sieve assembly uniformly over the residue classes `n ≡ r₀ (mod 2 * d^2)`.
-/

noncomputable section

/-! === Part1_ClassRoots.lean === -/

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff
open Finset MeasureTheory Set Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity

namespace Conjectures.QuadraticPrimes.RedAForcedClass

/-! ## Section 1: Congruence class modulo 2d^2 and branch roots -/

def classMod (d : ℕ) : ℕ := 2 * d ^ 2

def classRoot (d r : ℕ) : ℕ := if Odd r then r else r + d ^ 2

theorem odd_of_sq_dvd_sq_add_one {d r : ℕ} (h : d ^ 2 ∣ r ^ 2 + 1) : Odd d := by
  by_contra hnot
  have heven : Even d := Nat.not_odd_iff_even.mp hnot
  obtain ⟨k, rfl⟩ := heven
  have h4 : 4 ∣ (k + k) ^ 2 := ⟨k ^ 2, by ring⟩
  have h4r : 4 ∣ r ^ 2 + 1 := h4.trans h
  obtain ⟨m, hm⟩ := h4r
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have : (t + t) ^ 2 + 1 = 4 * t ^ 2 + 1 := by ring
    omega
  · have : (2 * t + 1) ^ 2 + 1 = 4 * (t ^ 2 + t) + 2 := by ring
    omega

theorem classMod_pos {d : ℕ} (hd : 1 ≤ d) : 0 < classMod d := by
  unfold classMod
  positivity

theorem classRoot_lt {d r : ℕ} (hr : r < d ^ 2) : classRoot d r < classMod d := by
  unfold classRoot classMod
  split_ifs <;> omega

theorem classRoot_odd {d r : ℕ} (hd : Odd d) : Odd (classRoot d r) := by
  unfold classRoot
  split_ifs with h
  · exact h
  · have hdsq : Odd (d ^ 2) := hd.pow
    have hre : Even r := Nat.not_odd_iff_even.mp h
    exact hre.add_odd hdsq

theorem classRoot_mod_sq {d r : ℕ} (hr : r < d ^ 2) :
    classRoot d r % (d ^ 2) = r := by
  unfold classRoot
  split_ifs with h
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem classMod_dvd_classRoot_sq_add_one {d r : ℕ} (h : d ^ 2 ∣ r ^ 2 + 1) :
    classMod d ∣ (classRoot d r) ^ 2 + 1 := by
  have hd : Odd d := odd_of_sq_dvd_sq_add_one h
  have h2 : 2 ∣ (classRoot d r) ^ 2 + 1 := by
    obtain ⟨t, ht⟩ := classRoot_odd hd
    refine ⟨2 * t ^ 2 + 2 * t + 1, ?_⟩
    rw [ht]; ring
  have hd2 : d ^ 2 ∣ (classRoot d r) ^ 2 + 1 := by
    unfold classRoot
    split_ifs with hr
    · exact h
    · obtain ⟨m, hm⟩ := h
      refine ⟨m + 2 * r + d ^ 2, ?_⟩
      calc (r + d ^ 2) ^ 2 + 1 = (r ^ 2 + 1) + d ^ 2 * (2 * r + d ^ 2) := by ring
        _ = d ^ 2 * m + d ^ 2 * (2 * r + d ^ 2) := by rw [hm]
        _ = d ^ 2 * (m + 2 * r + d ^ 2) := by ring
  have hcop : Nat.Coprime 2 (d ^ 2) := by
    have h2d : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd
    exact h2d.pow_right 2
  unfold classMod
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hd2

theorem odd_and_mod_iff_mod_classMod {d r n : ℕ} (hd : Odd d) (hr : r < d ^ 2) :
    (Odd n ∧ n % (d ^ 2) = r) ↔ n % classMod d = classRoot d r := by
  have hcop : Nat.Coprime 2 (d ^ 2) := (Nat.coprime_two_left.mpr hd).pow_right 2
  have hrlt := classRoot_lt hr
  have hrodd := classRoot_odd (r := r) hd
  have hrmod := classRoot_mod_sq hr
  constructor
  · rintro ⟨hnodd, hnmod⟩
    have h2 : n ≡ classRoot d r [MOD 2] := by
      change n % 2 = classRoot d r % 2
      rw [Nat.odd_iff.mp hnodd, Nat.odd_iff.mp hrodd]
    have hd2 : n ≡ classRoot d r [MOD d ^ 2] := by
      change n % (d ^ 2) = classRoot d r % (d ^ 2)
      rw [hnmod, hrmod]
    have hboth : n ≡ classRoot d r [MOD 2 * d ^ 2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hd2⟩
    change n % classMod d = classRoot d r % classMod d at hboth
    rwa [Nat.mod_eq_of_lt hrlt] at hboth
  · intro hmod
    have hmodEq : n ≡ classRoot d r [MOD 2 * d ^ 2] := by
      change n % classMod d = classRoot d r % classMod d
      rw [hmod, Nat.mod_eq_of_lt hrlt]
    obtain ⟨h2, hd2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmodEq
    constructor
    · rw [Nat.odd_iff]
      change n % 2 = classRoot d r % 2 at h2
      rw [h2, Nat.odd_iff.mp hrodd]
    · change n % (d ^ 2) = classRoot d r % (d ^ 2) at hd2
      rw [hd2, hrmod]

theorem nat_mod_eq_iff_int_dvd_sub {q₀ r₀ n : ℕ} (hr : r₀ < q₀) :
    n % q₀ = r₀ ↔ (q₀ : ℤ) ∣ (n : ℤ) - (r₀ : ℤ) := by
  constructor
  · intro h
    have hdiv : q₀ * (n / q₀) + r₀ = n := by
      have := Nat.div_add_mod n q₀
      omega
    refine ⟨(n / q₀ : ℕ), ?_⟩
    have hZ : (q₀ : ℤ) * ((n / q₀ : ℕ) : ℤ) + (r₀ : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
    linarith
  · rintro ⟨t, ht⟩
    have hEq : (n : ℤ) = (r₀ : ℤ) + (q₀ : ℤ) * t := by linarith
    have hmodZ : (n : ℤ) % (q₀ : ℤ) = (r₀ : ℤ) := by
      rw [hEq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg r₀) (by exact_mod_cast hr)]
    have hcast : ((n % q₀ : ℕ) : ℤ) = (r₀ : ℤ) := by
      rw [Int.natCast_emod]
      exact hmodZ
    exact_mod_cast hcast

/-! ## Branch roots modulo q₀ * k -/

def branchRoots (q₀ r₀ k : ℕ) : Finset (Fin (q₀ * k)) :=
  (quadraticRoots (q₀ * k)).filter (fun a => a.val % q₀ = r₀ % q₀)

theorem mem_branchRoots {q₀ r₀ k : ℕ} {a : Fin (q₀ * k)} :
    a ∈ branchRoots q₀ r₀ k ↔
      ((q₀ * k : ℕ) : ℤ) ∣ ((a.val : ℕ) : ℤ) ^ 2 + 1 ∧ a.val % q₀ = r₀ % q₀ := by
  simp [branchRoots, quadraticRoots]

theorem branchRoots_card_le (q₀ r₀ k : ℕ) :
    (branchRoots q₀ r₀ k).card ≤ (quadraticRoots (q₀ * k)).card :=
  Finset.card_filter_le _ _

theorem branchRoots_eq_empty_of_four_dvd {q₀ r₀ k : ℕ} (h4 : 4 ∣ q₀ * k) :
    branchRoots q₀ r₀ k = ∅ := by
  ext a
  simp only [mem_branchRoots, Finset.notMem_empty, iff_false, not_and]
  intro hd _
  have hnat : q₀ * k ∣ a.val ^ 2 + 1 := by exact_mod_cast hd
  have h4a : 4 ∣ a.val ^ 2 + 1 := h4.trans hnat
  obtain ⟨m, hm⟩ := h4a
  rcases Nat.even_or_odd a.val with ⟨t, ht⟩ | ⟨t, ht⟩
  · have : a.val ^ 2 + 1 = 4 * t ^ 2 + 1 := by rw [ht]; ring
    omega
  · have : a.val ^ 2 + 1 = 4 * (t ^ 2 + t) + 2 := by rw [ht]; ring
    omega

theorem branchRoots_card_eq_rho_of_coprime {q₀ r₀ k : ℕ}
    (hq₀ : 0 < q₀) (hk : 0 < k) (_hr₀ : r₀ < q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1)
    (hcop : k.Coprime q₀) :
    (branchRoots q₀ r₀ k).card = rho k := by
  have hcop' : q₀.Coprime k := hcop.symm
  have hrho : rho k = (quadraticRoots k).card := by
    rw [rho_eq_card, ← quadraticRoots_card_eq_range]
  rw [hrho]
  refine Finset.card_bij (fun (a : Fin (q₀ * k)) _ => (⟨a.val % k, Nat.mod_lt _ hk⟩ : Fin k)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hd, _⟩ := mem_branchRoots.mp ha
    have hnat : q₀ * k ∣ a.val ^ 2 + 1 := by exact_mod_cast hd
    have hkd : k ∣ a.val ^ 2 + 1 := (dvd_mul_left k q₀).trans hnat
    have hmodEq : (a.val % k) ^ 2 + 1 ≡ a.val ^ 2 + 1 [MOD k] := by
      exact ((Nat.mod_modEq a.val k).pow 2).add_right 1
    have hkmod : k ∣ (a.val % k) ^ 2 + 1 := (Nat.ModEq.dvd_iff hmodEq dvd_rfl).mpr hkd
    simp only [quadraticRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact_mod_cast hkmod
  · intro a₁ ha₁ a₂ ha₂ heq
    have hm1 : a₁.val % k = a₂.val % k := congrArg Fin.val heq
    have hq1 := (mem_branchRoots.mp ha₁).2
    have hq2 := (mem_branchRoots.mp ha₂).2
    have hmod_q : a₁.val ≡ a₂.val [MOD q₀] := hq1.trans hq2.symm
    have hmod_k : a₁.val ≡ a₂.val [MOD k] := hm1
    have hboth : a₁.val ≡ a₂.val [MOD q₀ * k] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop').mp ⟨hmod_q, hmod_k⟩
    change a₁.val % (q₀ * k) = a₂.val % (q₀ * k) at hboth
    rw [Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at hboth
    exact Fin.ext hboth
  · intro b hb
    have hbd : k ∣ b.val ^ 2 + 1 := by
      have h := (Finset.mem_filter.mp hb).2
      exact_mod_cast h
    let c := Nat.chineseRemainder hcop' r₀ b.val
    have hclt : c.val % (q₀ * k) < q₀ * k := Nat.mod_lt _ (Nat.mul_pos hq₀ hk)
    let a : Fin (q₀ * k) := ⟨c.val % (q₀ * k), hclt⟩
    have ha_q : a.val ≡ r₀ [MOD q₀] := by
      have h1 : a.val ≡ c.val [MOD q₀ * k] := Nat.mod_modEq c.val (q₀ * k)
      have h2 : a.val ≡ c.val [MOD q₀] := h1.of_dvd (dvd_mul_right q₀ k)
      exact h2.trans c.property.1
    have ha_k : a.val ≡ b.val [MOD k] := by
      have h1 : a.val ≡ c.val [MOD q₀ * k] := Nat.mod_modEq c.val (q₀ * k)
      have h2 : a.val ≡ c.val [MOD k] := h1.of_dvd (dvd_mul_left k q₀)
      exact h2.trans c.property.2
    have ha_dq : q₀ ∣ a.val ^ 2 + 1 :=
      (Nat.ModEq.dvd_iff ((ha_q.pow 2).add_right 1) dvd_rfl).mpr hroot
    have ha_dk : k ∣ a.val ^ 2 + 1 :=
      (Nat.ModEq.dvd_iff ((ha_k.pow 2).add_right 1) dvd_rfl).mpr hbd
    have ha_both : q₀ * k ∣ a.val ^ 2 + 1 := hcop'.mul_dvd_of_dvd_of_dvd ha_dq ha_dk
    refine ⟨a, mem_branchRoots.mpr ⟨by exact_mod_cast ha_both, ?_⟩, ?_⟩
    · exact ha_q
    · apply Fin.ext
      change a.val % k = b.val
      have hbk : b.val % k = b.val := Nat.mod_eq_of_lt b.isLt
      exact Eq.trans ha_k hbk

theorem branchRoots_card_one {q₀ r₀ : ℕ} (hq₀ : 0 < q₀) (hr₀ : r₀ < q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1) :
    (branchRoots q₀ r₀ 1).card = 1 := by
  have h := branchRoots_card_eq_rho_of_coprime hq₀ Nat.zero_lt_one hr₀ hroot (Nat.coprime_one_left q₀)
  rw [h, rho_eq_card]
  decide

/-! ## Class-restricted smoothed count and Poisson summation -/

noncomputable def classSmoothedCount (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℝ) (k : ℕ) : ℂ :=
  ∑' n : ℤ, if (q₀ : ℤ) ∣ n - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / X) else 0

theorem classSmoothedCount_summable (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (k : ℕ) :
    Summable (fun n : ℤ =>
      if (q₀ : ℤ) ∣ n - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / X) else 0) := by
  have hsum : Summable (fun n : ℤ => ‖w ((n : ℝ) / X)‖) := by
    simpa only [rescale_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (rescale w X⁻¹ (inv_ne_zero hX.ne'))
  apply Summable.of_norm
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  split_ifs <;> simp [norm_nonneg]

theorem classSmoothedCount_eq_nat_block (q₀ r₀ : ℕ) (hr₀ : r₀ < q₀) (w : 𝓢(ℝ, ℂ))
    {x : ℕ} (hx : 0 < x) (k : ℕ)
    (hsupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2) :
    classSmoothedCount q₀ r₀ w (x : ℝ) k =
      ∑ n ∈ Finset.Ioc x (2 * x),
        if n % q₀ = r₀ ∧ q₀ * k ∣ n ^ 2 + 1 then w ((n : ℝ) / (x : ℝ)) else 0 := by
  let embed : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  let block := (Finset.Ioc x (2 * x)).map embed
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [classSmoothedCount, tsum_eq_sum (s := block)]
  · dsimp only [block]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n _
    have hmod : ((q₀ : ℤ) ∣ (embed n) - (r₀ : ℤ)) ↔ n % q₀ = r₀ :=
      (nat_mod_eq_iff_int_dvd_sub hr₀).symm
    have hdiv : (((q₀ * k : ℕ) : ℤ) ∣ (embed n) ^ 2 + 1) ↔ q₀ * k ∣ n ^ 2 + 1 := by
      change (((q₀ * k : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 + 1) ↔ _
      exact_mod_cast (Iff.rfl : q₀ * k ∣ n ^ 2 + 1 ↔ q₀ * k ∣ n ^ 2 + 1)
    have hcast : (embed n : ℝ) = (n : ℝ) := by
      change ((n : ℤ) : ℝ) = (n : ℝ)
      exact Int.cast_natCast _
    simp only [hmod, hdiv, hcast]
  · intro n hn
    by_cases hcond : (q₀ : ℤ) ∣ n - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ n ^ 2 + 1
    · rw [ite_eq_left hcond]
      by_contra hw
      obtain ⟨hlo, hhi⟩ := hsupport hw
      have hloR : (x : ℝ) < (n : ℝ) := by
        simpa only [one_mul] using (lt_div_iff₀ hxR).mp hlo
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

theorem classSmoothedCount_re_nonneg (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, 0 ≤ (w t).re)
    {X : ℝ} (hX : 0 < X) (k : ℕ) :
    0 ≤ (classSmoothedCount q₀ r₀ w X k).re := by
  rw [classSmoothedCount, Complex.re_tsum (classSmoothedCount_summable q₀ r₀ w hX k)]
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact hw _
  · simp

theorem class_congruence_of_residue {q₀ r₀ k : ℕ} (hr₀ : r₀ < q₀) (a : Fin (q₀ * k)) (m : ℤ) :
    ((q₀ : ℤ) ∣ (m * ((q₀ * k : ℕ) : ℤ) + (a.val : ℤ)) - (r₀ : ℤ) ∧
      ((q₀ * k : ℕ) : ℤ) ∣ (m * ((q₀ * k : ℕ) : ℤ) + (a.val : ℤ)) ^ 2 + 1) ↔
    a ∈ branchRoots q₀ r₀ k := by
  have hq : ((q₀ : ℤ) ∣ (m * ((q₀ * k : ℕ) : ℤ) + (a.val : ℤ)) - (r₀ : ℤ)) ↔
      a.val % q₀ = r₀ % q₀ := by
    have heq : m * ((q₀ * k : ℕ) : ℤ) + (a.val : ℤ) - (r₀ : ℤ) =
        ((a.val : ℤ) - (r₀ : ℤ)) + (q₀ : ℤ) * (m * (k : ℤ)) := by push_cast; ring
    rw [heq, dvd_add_left (dvd_mul_right _ _), ← nat_mod_eq_iff_int_dvd_sub hr₀, Nat.mod_eq_of_lt hr₀]
  have hd := quadratic_congruence_of_class (q₀ * k) a m
  rw [hq, hd, mem_branchRoots]
  simp only [quadraticRoots, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

theorem classSmoothedCount_eq_residue_classes {q₀ r₀ k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k)
    (hr₀ : r₀ < q₀) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    classSmoothedCount q₀ r₀ w X k =
      ∑ a ∈ branchRoots q₀ r₀ k,
        ∑' m : ℤ, w (((m : ℝ) * ((q₀ * k : ℕ) : ℝ) + (a.val : ℝ)) / X) := by
  let Q := q₀ * k
  have hQ : 0 < Q := Nat.mul_pos hq₀ hk
  let : NeZero Q := ⟨hQ.ne'⟩
  let e : Fin Q × ℤ ≃ ℤ := (Equiv.prodComm (Fin Q) ℤ).trans (Int.divModEquiv Q).symm
  let f (n : ℤ) :=
    if (q₀ : ℤ) ∣ n - (r₀ : ℤ) ∧ (Q : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / X) else 0
  have hf : Summable f := classSmoothedCount_summable q₀ r₀ w hX k
  calc
    classSmoothedCount q₀ r₀ w X k = ∑' p : Fin Q × ℤ, f (e p) := (e.tsum_eq f).symm
    _ = ∑' a : Fin Q, ∑' m : ℤ, f (e (a, m)) := by
      have hprod : Summable (fun p : Fin Q × ℤ => f (e p)) := hf.comp_injective e.injective
      refine hprod.tsum_prod' (fun a => ?_)
      exact hprod.comp_injective (fun _ _ he => congrArg Prod.snd he)
    _ = ∑ a ∈ branchRoots q₀ r₀ k, ∑' m : ℤ, f (e (a, m)) := by
      rw [tsum_fintype]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hz (m : ℤ) : f (e (a, m)) = 0 := by
        unfold f
        change (if (q₀ : ℤ) ∣ (m * (Q : ℤ) + (a.val : ℤ)) - (r₀ : ℤ) ∧
            (Q : ℤ) ∣ (m * (Q : ℤ) + (a.val : ℤ)) ^ 2 + 1 then _ else 0) = 0
        exact ite_eq_right (fun hc => ha ((class_congruence_of_residue hr₀ a m).mp hc))
      simp only [hz, tsum_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply tsum_congr
      intro m
      unfold f
      have he : e (a, m) = m * (Q : ℤ) + (a.val : ℤ) := rfl
      rw [he, ite_eq_left ((class_congruence_of_residue hr₀ a m).mpr ha)]
      dsimp only [Q]
      push_cast
      rfl

noncomputable def branchPhaseSum (q₀ r₀ k : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ branchRoots q₀ r₀ k, residuePhase (q₀ * k) a h

theorem norm_branchPhaseSum_le_card (q₀ r₀ k : ℕ) (h : ℤ) :
    ‖branchPhaseSum q₀ r₀ k h‖ ≤ ((branchRoots q₀ r₀ k).card : ℝ) := by
  unfold branchPhaseSum
  exact (norm_sum_le _ _).trans_eq (by simp [norm_residuePhase])

theorem branchPhaseSum_zero (q₀ r₀ k : ℕ) :
    branchPhaseSum q₀ r₀ k 0 = ((branchRoots q₀ r₀ k).card : ℂ) := by
  simp [branchPhaseSum, residuePhase]

theorem branchPhaseFourier_summable (w : 𝓢(ℝ, ℂ)) (q₀ r₀ k : ℕ) :
    Summable (fun h : ℤ => (𝓕 w) (h : ℝ) * branchPhaseSum q₀ r₀ k h) := by
  simp only [branchPhaseSum, Finset.mul_sum]
  exact summable_sum (s := branchRoots q₀ r₀ k) (fun a _ => residueFourier_summable w (q₀ * k) a)

theorem summed_branch_poisson (w : 𝓢(ℝ, ℂ)) (q₀ r₀ k : ℕ) :
    (∑ a ∈ branchRoots q₀ r₀ k, ∑' m : ℤ, w ((a.val : ℝ) / ((q₀ * k : ℕ) : ℝ) + (m : ℝ))) =
      ∑' h : ℤ, (𝓕 w) (h : ℝ) * branchPhaseSum q₀ r₀ k h := by
  calc
    _ = ∑ a ∈ branchRoots q₀ r₀ k, ∑' h : ℤ, (𝓕 w) (h : ℝ) * residuePhase (q₀ * k) a h := by
      apply Finset.sum_congr rfl
      intro a _
      exact residue_poisson (q₀ * k) a w
    _ = _ := by
      simp only [branchPhaseSum, Finset.mul_sum]
      exact (Summable.tsum_finsetSum (s := branchRoots q₀ r₀ k)
        (fun a _ => residueFourier_summable w (q₀ * k) a)).symm

noncomputable def classSpectralTerm (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℝ) (k : ℕ) (h : ℤ) : ℂ :=
  ((X / ((q₀ * k : ℕ) : ℝ) : ℝ) : ℂ) * (𝓕 w) ((h : ℝ) * X / ((q₀ * k : ℕ) : ℝ)) *
    branchPhaseSum q₀ r₀ k h

theorem classSpectralTerm_eq_rescaled (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    {k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k) :
    classSpectralTerm q₀ r₀ w X k = fun h : ℤ =>
      (𝓕 (rescale w (((q₀ * k : ℕ) : ℝ) / X)
        (div_ne_zero (by exact_mod_cast (Nat.mul_pos hq₀ hk).ne') hX.ne'))) (h : ℝ) *
        branchPhaseSum q₀ r₀ k h := by
  have hQR : (0 : ℝ) < (q₀ * k : ℕ) := by exact_mod_cast Nat.mul_pos hq₀ hk
  have ha : 0 < ((q₀ * k : ℕ) : ℝ) / X := div_pos hQR hX
  funext h
  rw [fourier_rescale w ha, inv_div, div_div_eq_mul_div]
  rfl

theorem classSpectralTerm_summable (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    {k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k) :
    Summable (classSpectralTerm q₀ r₀ w X k) := by
  rw [classSpectralTerm_eq_rescaled q₀ r₀ w hX hq₀ hk]
  exact branchPhaseFourier_summable _ q₀ r₀ k

theorem classSmoothedCount_eq_poisson {q₀ r₀ k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k)
    (hr₀ : r₀ < q₀) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    classSmoothedCount q₀ r₀ w X k = ∑' h : ℤ, classSpectralTerm q₀ r₀ w X k h := by
  have hQ : 0 < q₀ * k := Nat.mul_pos hq₀ hk
  let g : 𝓢(ℝ, ℂ) := rescale w (((q₀ * k : ℕ) : ℝ) / X)
    (div_ne_zero (by exact_mod_cast hQ.ne') hX.ne')
  have hscale :
      (∑ a ∈ branchRoots q₀ r₀ k, ∑' m : ℤ, w (((m : ℝ) * ((q₀ * k : ℕ) : ℝ) + (a.val : ℝ)) / X)) =
        ∑ a ∈ branchRoots q₀ r₀ k, ∑' m : ℤ, g ((a.val : ℝ) / ((q₀ * k : ℕ) : ℝ) + (m : ℝ)) := by
    apply Finset.sum_congr rfl
    intro a _
    apply tsum_congr
    intro m
    exact (index_after_rescale w hX hQ a m).symm
  rw [classSpectralTerm_eq_rescaled q₀ r₀ w hX hq₀ hk,
      classSmoothedCount_eq_residue_classes hq₀ hk hr₀ w hX, hscale]
  exact summed_branch_poisson g q₀ r₀ k

noncomputable def classSmoothedDiscrepancy (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℝ) (k : ℕ) : ℂ :=
  classSmoothedCount q₀ r₀ w X k -
    ((X / ((q₀ * k : ℕ) : ℝ) : ℝ) : ℂ) * ((branchRoots q₀ r₀ k).card : ℂ) * (∫ t : ℝ, w t)

theorem classSmoothedDiscrepancy_eq_nonzero_modes {q₀ r₀ k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k)
    (hr₀ : r₀ < q₀) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    classSmoothedDiscrepancy q₀ r₀ w X k =
      ∑' h : ℤ, if h = 0 then 0 else classSpectralTerm q₀ r₀ w X k h := by
  have h0 : (𝓕 w) (0 : ℝ) = ∫ t : ℝ, w t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp
  have hmain : classSpectralTerm q₀ r₀ w X k 0 =
      ((X / ((q₀ * k : ℕ) : ℝ) : ℝ) : ℂ) * ((branchRoots q₀ r₀ k).card : ℂ) * (∫ t : ℝ, w t) := by
    simp [classSpectralTerm, branchPhaseSum_zero, h0, mul_right_comm]
  rw [classSmoothedDiscrepancy, ← hmain, classSmoothedCount_eq_poisson hq₀ hk hr₀ w hX,
      (classSpectralTerm_summable q₀ r₀ w hX hq₀ hk).tsum_eq_add_tsum_ite 0]
  exact add_sub_cancel_left _ _

theorem classSpectralTerm_far (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    {k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k) {H : ℝ} (hH : 0 < H) (A : ℕ) {n : ℤ}
    (hn : H < |(n : ℝ)|) :
    ‖classSpectralTerm q₀ r₀ w X k n‖ ≤
      (SchwartzMap.seminorm ℂ (A + 2) 0 (𝓕 w) * ((branchRoots q₀ r₀ k).card : ℝ) /
        ((X / ((q₀ * k : ℕ) : ℝ)) ^ (A + 1) * H ^ A)) * ((n : ℝ) ^ 2)⁻¹ := by
  have hQR : (0 : ℝ) < (q₀ * k : ℕ) := by exact_mod_cast Nat.mul_pos hq₀ hk
  let L : ℝ := X / ((q₀ * k : ℕ) : ℝ)
  let S : ℝ := |(n : ℝ)|
  let C : ℝ := SchwartzMap.seminorm ℂ (A + 2) 0 (𝓕 w)
  let R : ℝ := ((branchRoots q₀ r₀ k).card : ℝ)
  have hL : 0 < L := div_pos hX hQR
  have hS : 0 < S := hH.trans hn
  have hC : 0 ≤ C := apply_nonneg _ _
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hseminorm := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 w) (A + 2) ((n : ℝ) * L)
  have hnorm : ‖(n : ℝ) * L‖ = S * L := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL]
  rw [hnorm] at hseminorm
  have hdecay : ‖(𝓕 w) ((n : ℝ) * L)‖ ≤ C / (S * L) ^ (A + 2) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hseminorm)
  have hexp : L ^ (A + 2) = L ^ (A + 1) * L := pow_succ L (A + 1)
  have hfreq : H ^ A ≤ S ^ A := pow_le_pow_left₀ hH.le hn.le A
  change _ ≤ (C * R / (L ^ (A + 1) * H ^ A)) * ((n : ℝ) ^ 2)⁻¹
  calc
    ‖classSpectralTerm q₀ r₀ w X k n‖ = L * ‖(𝓕 w) ((n : ℝ) * L)‖ * ‖branchPhaseSum q₀ r₀ k n‖ := by
      unfold classSpectralTerm
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, mul_div_assoc]
    _ ≤ L * (C / (S * L) ^ (A + 2)) * R := by
      gcongr
      exact norm_branchPhaseSum_le_card q₀ r₀ k n
    _ = C * R / (L ^ (A + 1) * (S ^ A * S ^ 2)) := by
      rw [mul_pow, pow_add S A 2, hexp]
      field_simp
    _ ≤ C * R / (L ^ (A + 1) * (H ^ A * S ^ 2)) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hC hR) (by positivity)
      gcongr
    _ = _ := by
      have hsquare : S ^ 2 = (n : ℝ) ^ 2 := sq_abs _
      rw [← hsquare]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem classSmoothedDiscrepancy_short_le {q₀ r₀ k : ℕ} (hq₀ : 0 < q₀) (hk : 0 < k)
    (hr₀ : r₀ < q₀) (w : 𝓢(ℝ, ℂ)) (A : ℕ) {X : ℝ} (hX : 0 < X) :
    ‖classSmoothedDiscrepancy q₀ r₀ w X k‖ ≤
      shortPoissonConstant w A * ((branchRoots q₀ r₀ k).card : ℝ) *
        (((q₀ * k : ℕ) : ℝ) / X) ^ (A + 1) := by
  have hQR : (0 : ℝ) < (q₀ * k : ℕ) := by exact_mod_cast Nat.mul_pos hq₀ hk
  have hAll : classSmoothedDiscrepancy q₀ r₀ w X k =
      ∑' n : ℤ, if (1 / 2 : ℝ) < |(n : ℝ)| then classSpectralTerm q₀ r₀ w X k n else 0 := by
    rw [classSmoothedDiscrepancy_eq_nonzero_modes hq₀ hk hr₀ w hX]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst n; norm_num
    · have haI : 1 ≤ |n| := by
        rcases lt_or_gt_of_ne hn with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      have haR : (1 / 2 : ℝ) < |(n : ℝ)| := by
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast haI
        linarith
      rw [ite_eq_right hn, ite_eq_left haR]
  let K : ℝ := SchwartzMap.seminorm ℂ (A + 2) 0 (𝓕 w) * ((branchRoots q₀ r₀ k).card : ℝ) /
    ((X / ((q₀ * k : ℕ) : ℝ)) ^ (A + 1) * (1 / 2 : ℝ) ^ A)
  let f (n : ℤ) := if (1 / 2 : ℝ) < |(n : ℝ)| then classSpectralTerm q₀ r₀ w X k n else 0
  have hK : 0 ≤ K := by
    dsimp only [K]
    apply div_nonneg (mul_nonneg (apply_nonneg _ _) (Nat.cast_nonneg _))
    positivity
  have hbound (n : ℤ) : ‖f n‖ ≤ K * ((n : ℝ) ^ 2)⁻¹ := by
    dsimp only [f]
    split_ifs with h
    · exact classSpectralTerm_far q₀ r₀ w hX hq₀ hk (by norm_num) A h
    · rw [norm_zero]
      exact mul_nonneg hK (by positivity)
  have hmajor := intInverseSquare_summable.mul_left K
  have hs := hmajor.of_nonneg_of_le (fun n => norm_nonneg (f n)) hbound
  rw [hAll]
  calc
    ‖∑' n : ℤ, f n‖ ≤ ∑' n : ℤ, ‖f n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℤ, K * ((n : ℝ) ^ 2)⁻¹ := hs.tsum_le_tsum hbound hmajor
    _ = K * ∑' n : ℤ, ((n : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ = shortPoissonConstant w A * ((branchRoots q₀ r₀ k).card : ℝ) *
          (((q₀ * k : ℕ) : ℝ) / X) ^ (A + 1) := by
      unfold K shortPoissonConstant
      rw [div_pow, div_pow, div_pow, one_pow]
      field_simp [hX.ne', hQR.ne']

theorem classDiscrepancy_eq_reference_counts (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X Y : ℝ)
    (hY : 0 < Y) (k : ℕ) :
    classSmoothedDiscrepancy q₀ r₀ w X k =
      classSmoothedCount q₀ r₀ w X k - ((X / Y : ℝ) : ℂ) * classSmoothedCount q₀ r₀ w Y k +
        ((X / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ w Y k := by
  simp only [classSmoothedDiscrepancy, Complex.ofReal_div]
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  field_simp [hYc]
  ring

/-! ## Hybrid observed count matching rho(k)/k everywhere -/

noncomputable def classMainScale (q₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℝ) : ℝ :=
  (∫ t : ℝ, (w t).re) * X / (q₀ : ℝ)

noncomputable def hybridClassCount (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℝ) (k : ℕ) : ℝ :=
  if k.Coprime q₀ then (classSmoothedCount q₀ r₀ w X k).re
  else classMainScale q₀ w X * (rho k : ℝ) / (k : ℝ)

noncomputable def hybridClassError (q₀ r₀ : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℝ) (k : ℕ) : ℝ :=
  hybridClassCount q₀ r₀ w X k - classMainScale q₀ w X * (rho k : ℝ) / (k : ℝ)

theorem hybridClassCount_nonneg {q₀ r₀ : ℕ} (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, 0 ≤ (w t).re)
    {X : ℝ} (hX : 0 < X) (k : ℕ) :
    0 ≤ hybridClassCount q₀ r₀ w X k := by
  unfold hybridClassCount
  split_ifs
  · exact classSmoothedCount_re_nonneg q₀ r₀ w hw hX k
  · unfold classMainScale
    have hI : 0 ≤ ∫ t : ℝ, (w t).re := integral_nonneg hw
    positivity

theorem hybridClassError_eq_zero_of_not_coprime {q₀ r₀ : ℕ} (w : 𝓢(ℝ, ℂ)) (X : ℝ) {k : ℕ}
    (hk : ¬ k.Coprime q₀) :
    hybridClassError q₀ r₀ w X k = 0 := by
  unfold hybridClassError hybridClassCount
  simp [hk]

theorem hybridClassError_eq_discrepancy_re_of_coprime {q₀ r₀ k : ℕ}
    (hq₀ : 0 < q₀) (hk : 0 < k) (hr₀ : r₀ < q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1)
    (hcop : k.Coprime q₀) (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0) (X : ℝ) :
    hybridClassError q₀ r₀ w X k = (classSmoothedDiscrepancy q₀ r₀ w X k).re := by
  unfold hybridClassError hybridClassCount classMainScale classSmoothedDiscrepancy
  rw [ite_eq_left hcop, Complex.sub_re]
  congr 1
  have hcard : (branchRoots q₀ r₀ k).card = rho k :=
    branchRoots_card_eq_rho_of_coprime hq₀ hk hr₀ hroot hcop
  have hint : (∫ t : ℝ, w t) = ((∫ t : ℝ, (w t).re : ℝ) : ℂ) := by
    have hEq : (fun t => w t) = fun t => Complex.ofRealCLM (w t).re := by
      funext t
      exact Complex.ext rfl (by simp [hw t])
    rw [hEq]
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (Complex.reCLM.integrable_comp (w.integrable))
  rw [hcard, hint]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, Nat.cast_mul]
  have hqR : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hqR, hkR]

theorem classPrimeMass_eq_hybrid_sum {q₀ r₀ x : ℕ} (hq₀ : 0 < q₀) (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) (hx : 0 < x) (hqx : q₀ ≤ x)
    (w : 𝓢(ℝ, ℂ)) (hsupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2) (keep : ℕ → Prop) :
    primeMass x (fun n => if n % q₀ = r₀ then (w ((n : ℝ) / (x : ℝ))).re else 0) keep =
      ∑ p ∈ primeModuli x keep, hybridClassCount q₀ r₀ w (x : ℝ) p * Real.log (p : ℝ) := by
  let block := Finset.Ioc x (2 * x)
  let primes := primeModuli x keep
  have hpmod (p : ℕ) : p ∈ primes ↔
      (x < p ∧ p ≤ (2 * x) ^ 2 + 1) ∧ (Nat.Prime p ∧ keep p) := by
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
  have hcolumn (p : ℕ) (hp : p ∈ primes) :
      hybridClassCount q₀ r₀ w (x : ℝ) p =
        ∑ n ∈ block,
          if p ∣ n ^ 2 + 1 then (if n % q₀ = r₀ then (w ((n : ℝ) / (x : ℝ))).re else 0) else 0 := by
    obtain ⟨⟨hpx, _⟩, hpPrime, _⟩ := (hpmod p).mp hp
    have hqp : q₀ < p := hqx.trans_lt hpx
    have hcop : p.Coprime q₀ :=
      hpPrime.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hq₀ hd).not_gt hqp)
    rw [hybridClassCount, ite_eq_left hcop, classSmoothedCount_eq_nat_block q₀ r₀ hr₀ w hx p hsupport]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hiff : (n % q₀ = r₀ ∧ q₀ * p ∣ n ^ 2 + 1) ↔ (p ∣ n ^ 2 + 1 ∧ n % q₀ = r₀) := by
      constructor
      · rintro ⟨hmod, hqp_dvd⟩
        exact ⟨(dvd_mul_left p q₀).trans hqp_dvd, hmod⟩
      · rintro ⟨hpd, hmod⟩
        have hq_dvd : q₀ ∣ n ^ 2 + 1 := by
          have hme : n ≡ r₀ [MOD q₀] := by
            change n % q₀ = r₀ % q₀
            rw [hmod, Nat.mod_eq_of_lt hr₀]
          exact (Nat.ModEq.dvd_iff ((hme.pow 2).add_right 1) dvd_rfl).mpr hroot
        exact ⟨hmod, hcop.symm.mul_dvd_of_dvd_of_dvd hq_dvd hpd⟩
    by_cases h1 : p ∣ n ^ 2 + 1
    · by_cases h2 : n % q₀ = r₀
      · have hc : n % q₀ = r₀ ∧ q₀ * p ∣ n ^ 2 + 1 := hiff.mpr ⟨h1, h2⟩
        simp [h1, h2, hc]
      · have hc : ¬ (n % q₀ = r₀ ∧ q₀ * p ∣ n ^ 2 + 1) := fun h => h2 h.1
        simp [h1, h2]
    · have hc : ¬ (n % q₀ = r₀ ∧ q₀ * p ∣ n ^ 2 + 1) := fun h => h1 ((dvd_mul_left p q₀).trans h.2)
      simp [h1, hc]
  calc
    primeMass x (fun n => if n % q₀ = r₀ then (w ((n : ℝ) / (x : ℝ))).re else 0) keep
        = ∑ n ∈ block, ∑ p ∈ primes,
            (if p ∣ n ^ 2 + 1 then (if n % q₀ = r₀ then (w ((n : ℝ) / (x : ℝ))).re else 0) else 0) *
              Real.log (p : ℝ) := by
      unfold primeMass
      apply Finset.sum_congr rfl
      intro n hn
      rw [hset n hn, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hd : p ∣ n ^ 2 + 1 <;> simp [hd]
    _ = ∑ p ∈ primes, (∑ n ∈ block,
            if p ∣ n ^ 2 + 1 then (if n % q₀ = r₀ then (w ((n : ℝ) / (x : ℝ))).re else 0) else 0) *
              Real.log (p : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
    _ = ∑ p ∈ primes, hybridClassCount q₀ r₀ w (x : ℝ) p * Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hcolumn p hp]

end Conjectures.QuadraticPrimes.RedAForcedClass
end

/-! === Part2_ClassChebyshev.lean === -/

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff
open Finset MeasureTheory Set Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open GoldbachRoughFifth.AnalyticInput.WeightedTorusJets.Mertens

namespace Conjectures.QuadraticPrimes.RedAForcedClass

/-! ## Section 2: Elementary Pell bound, prime-power roots, and Chebyshev lower bound -/

/-- For any `m ≥ 1` and `X ≥ 1`, at most 3 integers `n ∈ (X, 2X]` satisfy `n^2 + 1 = m * p^2`. -/
theorem pell_step_double {m n₁ n₂ p₁ p₂ : ℕ} (hm : 1 ≤ m) (h12 : n₁ < n₂)
    (he1 : n₁ ^ 2 + 1 = m * p₁ ^ 2) (he2 : n₂ ^ 2 + 1 = m * p₂ ^ 2) :
    2 * ((n₁ : ℝ) + (p₁ : ℝ) * Real.sqrt (m : ℝ)) ≤ (n₂ : ℝ) + (p₂ : ℝ) * Real.sqrt (m : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hmR
  have hp12 : p₁ < p₂ := by
    by_contra h
    have hle : p₂ ≤ p₁ := Nat.le_of_not_gt h
    have hsqle : p₂ ^ 2 ≤ p₁ ^ 2 := Nat.pow_le_pow_left hle 2
    have hmul : m * p₂ ^ 2 ≤ m * p₁ ^ 2 := Nat.mul_le_mul_left m hsqle
    nlinarith
  have hBpos : n₁ * p₂ < p₁ * n₂ := by
    have hsq1 : (n₁ * p₂) ^ 2 < (p₁ * n₂) ^ 2 := by
      have h1 : (p₁ * n₂) ^ 2 = p₁ ^ 2 * (m * p₂ ^ 2 - 1) := by
        have : n₂ ^ 2 = m * p₂ ^ 2 - 1 := by omega
        calc (p₁ * n₂) ^ 2 = p₁ ^ 2 * n₂ ^ 2 := by ring
          _ = p₁ ^ 2 * (m * p₂ ^ 2 - 1) := by rw [this]
      have h2 : (n₁ * p₂) ^ 2 = p₂ ^ 2 * (m * p₁ ^ 2 - 1) := by
        have : n₁ ^ 2 = m * p₁ ^ 2 - 1 := by omega
        calc (n₁ * p₂) ^ 2 = p₂ ^ 2 * n₁ ^ 2 := by ring
          _ = p₂ ^ 2 * (m * p₁ ^ 2 - 1) := by rw [this]
      have he1Z : (n₁ : ℤ) ^ 2 + 1 = (m : ℤ) * (p₁ : ℤ) ^ 2 := by exact_mod_cast he1
      have he2Z : (n₂ : ℤ) ^ 2 + 1 = (m : ℤ) * (p₂ : ℤ) ^ 2 := by exact_mod_cast he2
      have hdiff : ((p₁ * n₂ : ℕ) : ℤ) ^ 2 - ((n₁ * p₂ : ℕ) : ℤ) ^ 2 = (p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2 := by
        push_cast
        linear_combination (p₁ : ℤ) ^ 2 * he2Z - (p₂ : ℤ) ^ 2 * he1Z
      have hp12Z : (p₁ : ℤ) < (p₂ : ℤ) := by exact_mod_cast hp12
      have hposZ : (0 : ℤ) < (p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2 := by nlinarith
      have hltZ : ((n₁ * p₂ : ℕ) : ℤ) ^ 2 < ((p₁ * n₂ : ℕ) : ℤ) ^ 2 := by linarith
      exact_mod_cast hltZ
    by_contra h
    have h' : p₁ * n₂ ≤ n₁ * p₂ := not_lt.mp h
    exact absurd (Nat.pow_le_pow_left h' 2) (not_le.mpr hsq1)
  have hApos : n₁ * n₂ < m * p₁ * p₂ := by
    have he1Z : (n₁ : ℤ) ^ 2 + 1 = (m : ℤ) * (p₁ : ℤ) ^ 2 := by exact_mod_cast he1
    have he2Z : (n₂ : ℤ) ^ 2 + 1 = (m : ℤ) * (p₂ : ℤ) ^ 2 := by exact_mod_cast he2
    have hdiff : ((m * p₁ * p₂ : ℕ) : ℤ) ^ 2 - ((n₁ * n₂ : ℕ) : ℤ) ^ 2 =
        (m : ℤ) * ((p₁ : ℤ) ^ 2 + (p₂ : ℤ) ^ 2) - 1 := by
      push_cast
      have h1 : (n₁ : ℤ) ^ 2 = (m : ℤ) * (p₁ : ℤ) ^ 2 - 1 := by linarith
      have h2 : (n₂ : ℤ) ^ 2 = (m : ℤ) * (p₂ : ℤ) ^ 2 - 1 := by linarith
      calc ((m : ℤ) * p₁ * p₂) ^ 2 - (n₁ * n₂ : ℤ) ^ 2
          = (m : ℤ) ^ 2 * (p₁ : ℤ) ^ 2 * (p₂ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2 * (n₂ : ℤ) ^ 2 := by ring
        _ = (m : ℤ) ^ 2 * (p₁ : ℤ) ^ 2 * (p₂ : ℤ) ^ 2 -
              ((m : ℤ) * (p₁ : ℤ) ^ 2 - 1) * ((m : ℤ) * (p₂ : ℤ) ^ 2 - 1) := by rw [h1, h2]
        _ = (m : ℤ) * ((p₁ : ℤ) ^ 2 + (p₂ : ℤ) ^ 2) - 1 := by ring
    have hp2pos : 1 ≤ p₂ := by omega
    have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hp2Z : (1 : ℤ) ≤ (p₂ : ℤ) := by exact_mod_cast hp2pos
    have hgt : (0 : ℤ) < (m : ℤ) * ((p₁ : ℤ) ^ 2 + (p₂ : ℤ) ^ 2) - 1 := by
      have : (1 : ℤ) ≤ (p₁ : ℤ) ^ 2 + (p₂ : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hltZ : ((n₁ * n₂ : ℕ) : ℤ) ^ 2 < ((m * p₁ * p₂ : ℕ) : ℤ) ^ 2 := by linarith
    have hltN : (n₁ * n₂) ^ 2 < (m * p₁ * p₂) ^ 2 := by exact_mod_cast hltZ
    by_contra h
    have h' : m * p₁ * p₂ ≤ n₁ * n₂ := not_lt.mp h
    exact absurd (Nat.pow_le_pow_left h' 2) (not_le.mpr hltN)
  let A : ℝ := (m : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)
  let B : ℝ := (p₁ : ℝ) * (n₂ : ℝ) - (n₁ : ℝ) * (p₂ : ℝ)
  have hA1 : (1 : ℝ) ≤ A := by
    have : n₁ * n₂ + 1 ≤ m * p₁ * p₂ := hApos
    have hR : (n₁ : ℝ) * (n₂ : ℝ) + 1 ≤ (m : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast this
    dsimp only [A]; linarith
  have hB1 : (1 : ℝ) ≤ B := by
    have : n₁ * p₂ + 1 ≤ p₁ * n₂ := hBpos
    have hR : (n₁ : ℝ) * (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast this
    dsimp only [B]; linarith
  have hAB : (2 : ℝ) ≤ A + B * Real.sqrt (m : ℝ) := by nlinarith
  have he1R : (n₁ : ℝ) ^ 2 + 1 = (m : ℝ) * (p₁ : ℝ) ^ 2 := by exact_mod_cast he1
  have hmul : ((n₁ : ℝ) + (p₁ : ℝ) * Real.sqrt (m : ℝ)) * (A + B * Real.sqrt (m : ℝ)) =
      (n₂ : ℝ) + (p₂ : ℝ) * Real.sqrt (m : ℝ) := by
    dsimp only [A, B]
    have hstep : ((n₁ : ℝ) + (p₁ : ℝ) * Real.sqrt (m : ℝ)) *
        (((m : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)) +
          ((p₁ : ℝ) * (n₂ : ℝ) - (n₁ : ℝ) * (p₂ : ℝ)) * Real.sqrt (m : ℝ)) =
        (((m : ℝ) * (p₁ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) * (n₂ : ℝ)) +
        (((m : ℝ) * (p₁ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) * (p₂ : ℝ)) * Real.sqrt (m : ℝ) := by
      have hs : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := by
        rw [← pow_two]; exact hsq
      linear_combination ((p₁ : ℝ) * ((p₁ : ℝ) * (n₂ : ℝ) - (n₁ : ℝ) * (p₂ : ℝ))) * hs
    rw [hstep]
    have h1 : (m : ℝ) * (p₁ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2 = 1 := by linarith
    rw [h1]
    ring
  have hpos1 : 0 ≤ (n₁ : ℝ) + (p₁ : ℝ) * Real.sqrt (m : ℝ) := by positivity
  rw [← hmul]
  nlinarith

theorem pell_block_card_le_three {m X : ℕ} (hm : 1 ≤ m) (hX : 1 ≤ X) :
    ((Finset.Ioc X (2 * X)).filter (fun n => ∃ p : ℕ, n ^ 2 + 1 = m * p ^ 2)).card ≤ 3 := by
  let S := (Finset.Ioc X (2 * X)).filter (fun n => ∃ p : ℕ, n ^ 2 + 1 = m * p ^ 2)
  change S.card ≤ 3
  by_contra hgt
  have h4 : 4 ≤ S.card := by omega
  let L := S.sort (· ≤ ·)
  have hLlen : 4 ≤ L.length := by rwa [Finset.length_sort]
  have hLsorted : L.Pairwise (· < ·) := by
    have hle := S.pairwise_sort (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨hab, hne⟩ => lt_of_le_of_ne hab hne
  have h01 : L[0] < L[1] := List.pairwise_iff_getElem.mp hLsorted 0 1 (by omega) (by omega) (by omega)
  have h12 : L[1] < L[2] := List.pairwise_iff_getElem.mp hLsorted 1 2 (by omega) (by omega) (by omega)
  have h23 : L[2] < L[3] := List.pairwise_iff_getElem.mp hLsorted 2 3 (by omega) (by omega) (by omega)
  have hmem (i : ℕ) (hi : i < 4) : L[i] ∈ S :=
    (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem (lt_of_lt_of_le hi hLlen))
  obtain ⟨hI0, p0, hp0⟩ := Finset.mem_filter.mp (hmem 0 (by omega))
  obtain ⟨_, p1, hp1⟩ := Finset.mem_filter.mp (hmem 1 (by omega))
  obtain ⟨_, p2, hp2⟩ := Finset.mem_filter.mp (hmem 2 (by omega))
  obtain ⟨hI3, p3, hp3⟩ := Finset.mem_filter.mp (hmem 3 (by omega))
  have hs01 := pell_step_double hm h01 hp0 hp1
  have hs12 := pell_step_double hm h12 hp1 hp2
  have hs23 := pell_step_double hm h23 hp2 hp3
  have hX0 : (X : ℝ) < (L[0] : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hI0).1
  have hL3 : (L[3] : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hI3).2
  have hp3_le : (p3 : ℝ) * Real.sqrt (m : ℝ) ≤ (L[3] : ℝ) + 1 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hsq : ((p3 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = (L[3] : ℝ) ^ 2 + 1 := by
      rw [mul_pow, Real.sq_sqrt hm0]
      have : (L[3] : ℝ) ^ 2 + 1 = (m : ℝ) * (p3 : ℝ) ^ 2 := by exact_mod_cast hp3
      linarith
    have hle : ((p3 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ ((L[3] : ℝ) + 1) ^ 2 := by
      rw [hsq]
      nlinarith [Nat.cast_nonneg (α := ℝ) L[3]]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p3) (Real.sqrt_nonneg (m : ℝ)),
      Nat.cast_nonneg (α := ℝ) L[3]]
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hu0 : (X : ℝ) < (L[0] : ℝ) + (p0 : ℝ) * Real.sqrt (m : ℝ) := by
    have : 0 ≤ (p0 : ℝ) * Real.sqrt (m : ℝ) := by positivity
    linarith
  have hu3 : (L[3] : ℝ) + (p3 : ℝ) * Real.sqrt (m : ℝ) ≤ 5 * (X : ℝ) := by linarith
  linarith

/-! ## Elementary residue-class and odd prime-power root bounds -/

theorem fiber_card_le_div_add_one (x q r : ℕ) (_hq : 0 < q) :
    ((Finset.Ioc x (2 * x)).filter (fun n => n % q = r)).card ≤ x / q + 1 := by
  let S := (Finset.Ioc x (2 * x)).filter (fun n => n % q = r)
  change S.card ≤ x / q + 1
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    have hmI : x < m ∧ m ≤ 2 * x := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hmR : m % q = r := (Finset.mem_filter.mp hm).2
    let f : ℕ → ℕ := fun n => (n - m) / q
    have hcard : S.card ≤ (Finset.range (x / q + 1)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro n hn
        have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        have hmn : m ≤ n := S.min'_le n hn
        have hdiff : n - m ≤ x := by omega
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdiff))
      · intro n₁ hn₁ n₂ hn₂ hEq
        have hmn1 : m ≤ n₁ := S.min'_le n₁ hn₁
        have hmn2 : m ≤ n₂ := S.min'_le n₂ hn₂
        have hr1 : n₁ % q = r := (Finset.mem_filter.mp hn₁).2
        have hr2 : n₂ % q = r := (Finset.mem_filter.mp hn₂).2
        have hd1 : q ∣ n₁ - m := (Nat.modEq_iff_dvd' hmn1).mp (hmR.trans hr1.symm)
        have hd2 : q ∣ n₂ - m := (Nat.modEq_iff_dvd' hmn2).mp (hmR.trans hr2.symm)
        have hmul : q * ((n₁ - m) / q) = q * ((n₂ - m) / q) := congrArg (q * ·) hEq
        rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2] at hmul
        omega
    simpa [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem odd_prime_pow_roots_le_two {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    ((Finset.range (p ^ k)).filter (fun s => p ^ k ∣ s ^ 2 + 1)).card ≤ 2 := by
  have hpair : ∀ r s : ℕ, r < p ^ k → s < p ^ k → p ^ k ∣ r ^ 2 + 1 → p ^ k ∣ s ^ 2 + 1 →
      r = s ∨ r + s = p ^ k := by
    intro r s hrlt hslt hr hs
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hpr : ¬ p ∣ r := by
      intro h
      have h1 : p ∣ r ^ 2 + 1 := (dvd_pow_self p hk.ne').trans hr
      have h2 : p ∣ r ^ 2 := by simpa [pow_two] using dvd_mul_of_dvd_left h r
      have h3 : p ∣ 1 := by
        have := Nat.dvd_sub h1 h2
        simpa [Nat.add_sub_cancel_left] using this
      exact hp.not_dvd_one h3
    have hZ : ((p ^ k : ℕ) : ℤ) ∣ ((r : ℤ) - (s : ℤ)) * ((r : ℤ) + (s : ℤ)) := by
      have h1 : ((p ^ k : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by exact_mod_cast hr
      have h2 : ((p ^ k : ℕ) : ℤ) ∣ (s : ℤ) ^ 2 + 1 := by exact_mod_cast hs
      have hsub := dvd_sub h1 h2
      have hfac : ((r : ℤ) ^ 2 + 1) - ((s : ℤ) ^ 2 + 1) = ((r : ℤ) - (s : ℤ)) * ((r : ℤ) + (s : ℤ)) := by ring
      rwa [hfac] at hsub
    by_cases hpd : (p : ℤ) ∣ (r : ℤ) - (s : ℤ)
    · have hnot : ¬ (p : ℤ) ∣ (r : ℤ) + (s : ℤ) := by
        intro hps
        have h2r : (p : ℤ) ∣ 2 * (r : ℤ) := by
          have := dvd_add hpd hps
          have heq : ((r : ℤ) - (s : ℤ)) + ((r : ℤ) + (s : ℤ)) = 2 * (r : ℤ) := by ring
          rwa [heq] at this
        have h2rN : p ∣ 2 * r := by exact_mod_cast h2r
        rcases hp.dvd_mul.mp h2rN with h2 | hr'
        · have := Nat.le_of_dvd (by norm_num) h2
          have := hp.two_le; omega
        · exact hpr hr'
      have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((r : ℤ) + (s : ℤ)) := by
        rw [Nat.cast_pow]
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hprimeZ.coprime_iff_not_dvd.mpr hnot).pow_left
      have hdiv : ((p ^ k : ℕ) : ℤ) ∣ (r : ℤ) - (s : ℤ) := hcop.dvd_of_dvd_mul_right hZ
      obtain ⟨t, ht⟩ := hdiv
      have hrltZ : (r : ℤ) < (p ^ k : ℕ) := by exact_mod_cast hrlt
      have hsltZ : (s : ℤ) < (p ^ k : ℕ) := by exact_mod_cast hslt
      have ht0 : t = 0 := by nlinarith
      left
      have heqZ : (r : ℤ) = (s : ℤ) := by rw [ht0, mul_zero] at ht; linarith
      exact_mod_cast heqZ
    · have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((r : ℤ) - (s : ℤ)) := by
        rw [Nat.cast_pow]
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hprimeZ.coprime_iff_not_dvd.mpr hpd).pow_left
      have hdiv : ((p ^ k : ℕ) : ℤ) ∣ (r : ℤ) + (s : ℤ) := hcop.dvd_of_dvd_mul_left hZ
      have hdivN : p ^ k ∣ r + s := by exact_mod_cast hdiv
      have hne0 : r + s ≠ 0 := by
        intro h0
        have hr0 : r = 0 := by omega
        rw [hr0] at hr
        have hle := Nat.le_of_dvd (by norm_num) hr
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p)
        omega
      right
      exact Nat.eq_of_dvd_of_lt_two_mul hne0 hdivN (by omega)
  by_cases hne : ((Finset.range (p ^ k)).filter (fun s => p ^ k ∣ s ^ 2 + 1)).Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    obtain ⟨hr0lt, hr0d⟩ := Finset.mem_filter.mp hr0
    have hsub : ((Finset.range (p ^ k)).filter (fun s => p ^ k ∣ s ^ 2 + 1)) ⊆
        ({r0, p ^ k - r0} : Finset ℕ) := by
      intro s hs
      obtain ⟨hslt, hsd⟩ := Finset.mem_filter.mp hs
      rcases hpair r0 s (Finset.mem_range.mp hr0lt) (Finset.mem_range.mp hslt) hr0d hsd with h | h
      · simp [h]
      · have h2 : s = p ^ k - r0 := by omega
        simp [h2]
    calc ((Finset.range (p ^ k)).filter (fun s => p ^ k ∣ s ^ 2 + 1)).card
        ≤ ({r0, p ^ k - r0} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := by
        have := Finset.card_insert_le r0 ({p ^ k - r0} : Finset ℕ)
        simp only [Finset.card_singleton] at this
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

theorem branch_prime_pow_roots_le_two {q₀ r₀ p k : ℕ} (hq₀ : 0 < q₀) (_hr₀ : r₀ < q₀)
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    ((Finset.range (q₀ * p ^ k)).filter (fun s => s % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ s ^ 2 + 1)).card ≤ 2 := by
  let a := q₀.factorization p
  let M := q₀ / p ^ a
  have hpa : p ^ a ∣ q₀ := Nat.ordProj_dvd q₀ p
  have hMmul : M * p ^ a = q₀ := Nat.div_mul_cancel hpa
  have hMpos : 0 < M := by
    by_contra h
    have h0 : M = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, zero_mul] at hMmul
    exact hq₀.ne' hMmul.symm
  have hnotdvd : ¬ p ∣ M := by
    intro hd
    have hpow : p ^ (a + 1) ∣ q₀ := by
      obtain ⟨t, ht⟩ := hd
      refine ⟨t, ?_⟩
      rw [← hMmul, ht, pow_succ]; ring
    have hle : a + 1 ≤ a := (hp.pow_dvd_iff_le_factorization hq₀.ne').mp hpow
    omega
  have hcop : Nat.Coprime M (p ^ (a + k)) :=
    (hp.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right (a + k)
  have hQeq : q₀ * p ^ k = M * p ^ (a + k) := by
    rw [← hMmul, mul_assoc, ← pow_add]
  let S := (Finset.range (q₀ * p ^ k)).filter (fun s => s % q₀ = r₀ ∧ p ^ (a + k) ∣ s ^ 2 + 1)
  let T := (Finset.range (p ^ (a + k))).filter (fun t => p ^ (a + k) ∣ t ^ 2 + 1)
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun s => s % p ^ (a + k)) ?_ ?_
    · intro s hs
      obtain ⟨_, _, hsd⟩ := Finset.mem_filter.mp hs
      have hmodEq : (s % p ^ (a + k)) ^ 2 + 1 ≡ s ^ 2 + 1 [MOD p ^ (a + k)] :=
        ((Nat.mod_modEq s (p ^ (a + k))).pow 2).add_right 1
      have htd : p ^ (a + k) ∣ (s % p ^ (a + k)) ^ 2 + 1 :=
        (Nat.ModEq.dvd_iff hmodEq dvd_rfl).mpr hsd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), htd⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      obtain ⟨hs1lt, hs1mod, _⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hs2lt, hs2mod, _⟩ := Finset.mem_filter.mp hs₂
      have hM_dvd : M ∣ q₀ := ⟨p ^ a, by linarith [hMmul]⟩
      have hmodM : s₁ ≡ s₂ [MOD M] := by
        have hq : s₁ ≡ s₂ [MOD q₀] := hs1mod.trans hs2mod.symm
        exact hq.of_dvd hM_dvd
      have hmodP : s₁ ≡ s₂ [MOD p ^ (a + k)] := hEq
      have hboth : s₁ ≡ s₂ [MOD M * p ^ (a + k)] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodM, hmodP⟩
      rw [← hQeq] at hboth
      change s₁ % (q₀ * p ^ k) = s₂ % (q₀ * p ^ k) at hboth
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hs1lt),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hs2lt)] at hboth
      exact hboth
  exact hcard.trans (odd_prime_pow_roots_le_two hp hp2 (by omega))

theorem class_prime_pow_fiber_sum_le {q₀ r₀ x p k : ℕ} (hq₀ : 0 < q₀) (hr₀ : r₀ < q₀)
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    ((Finset.Ioc x (2 * x)).filter (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1)).card ≤
      2 * (x / (q₀ * p ^ k) + 1) := by
  let Q := q₀ * p ^ k
  have hQ : 0 < Q := Nat.mul_pos hq₀ (pow_pos hp.pos k)
  let R := (Finset.range Q).filter (fun s => s % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ s ^ 2 + 1)
  let A := (Finset.Ioc x (2 * x)).filter (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1)
  have hsub : A ⊆ R.biUnion (fun s => (Finset.Ioc x (2 * x)).filter (fun n => n % Q = s)) := by
    intro n hn
    obtain ⟨hnI, hnmod, hndvd⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_biUnion.mpr ⟨n % Q, ?_, Finset.mem_filter.mpr ⟨hnI, rfl⟩⟩
    have hq_dvd_Q : q₀ ∣ Q := dvd_mul_right q₀ (p ^ k)
    have hs_mod : (n % Q) % q₀ = r₀ := by
      have h1 : (n % Q) % q₀ = n % q₀ := (Nat.mod_modEq n Q).of_dvd hq_dvd_Q
      exact h1.trans hnmod
    have hp_dvd_Q : p ^ (q₀.factorization p + k) ∣ Q := by
      have hpa : p ^ q₀.factorization p ∣ q₀ := Nat.ordProj_dvd q₀ p
      rw [pow_add]
      exact mul_dvd_mul hpa dvd_rfl
    have hs_dvd : p ^ (q₀.factorization p + k) ∣ (n % Q) ^ 2 + 1 := by
      have h1 : (n % Q) ^ 2 + 1 ≡ n ^ 2 + 1 [MOD p ^ (q₀.factorization p + k)] :=
        (((Nat.mod_modEq n Q).of_dvd hp_dvd_Q).pow 2).add_right 1
      exact (Nat.ModEq.dvd_iff h1 dvd_rfl).mpr hndvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hQ), hs_mod, hs_dvd⟩
  calc A.card
      ≤ (R.biUnion (fun s => (Finset.Ioc x (2 * x)).filter (fun n => n % Q = s))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ R, ((Finset.Ioc x (2 * x)).filter (fun n => n % Q = s)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ R, (x / Q + 1) := Finset.sum_le_sum fun s _ => fiber_card_le_div_add_one x Q s hQ
    _ = R.card * (x / Q + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (x / Q + 1) := Nat.mul_le_mul_right _ (branch_prime_pow_roots_le_two hq₀ hr₀ hp hp2 hk)

/-! ## Fixed smooth Schwartz window on (1, 2) -/

def fixedDelta : ℝ := 1 / 4

theorem fixedDelta_pos : (0 : ℝ) < fixedDelta := by norm_num [fixedDelta]

theorem fixedDelta_le : fixedDelta ≤ 1 / 4 := by norm_num [fixedDelta]

noncomputable def fixedWindow : 𝓢(ℝ, ℂ) :=
  (smooth_window_hasCompactSupport fixedDelta_pos).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))))

theorem fixedWindow_im (t : ℝ) : (fixedWindow t).im = 0 := by
  change (Complex.ofReal (smoothWindow fixedDelta t)).im = 0
  simp

theorem fixedWindow_re (t : ℝ) : (fixedWindow t).re = smoothWindow fixedDelta t := by
  change (Complex.ofReal (smoothWindow fixedDelta t)).re = _
  simp

theorem fixedWindow_re_mem_unit (t : ℝ) : (fixedWindow t).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fixedWindow_re]
  exact smooth_window_mem_unit fixedDelta t

theorem fixedWindow_support : Function.support (fixedWindow : ℝ → ℂ) ⊆ Set.Ioc 1 2 := by
  intro t ht
  have hioo : t ∈ Set.Ioo (1 : ℝ) 2 := by
    by_contra h
    apply ht
    change Complex.ofReal (smoothWindow fixedDelta t) = 0
    rw [smooth_window_eq_zero fixedDelta_pos h, Complex.ofReal_zero]
  exact Set.Ioo_subset_Ioc_self hioo

noncomputable def fixedIntegral : ℝ := ∫ t : ℝ, (fixedWindow t).re

theorem fixedIntegral_bounds : 1 / 2 ≤ fixedIntegral ∧ fixedIntegral ≤ 1 := by
  have hEq : fixedIntegral = ∫ t : ℝ, smoothWindow fixedDelta t :=
    integral_congr_ae (Filter.Eventually.of_forall fixedWindow_re)
  rw [hEq]
  have hb := smooth_window_integral_bounds fixedDelta_pos fixedDelta_le
  norm_num [fixedDelta] at hb
  exact hb

theorem fixedIntegral_pos : 0 < fixedIntegral := by
  linarith [fixedIntegral_bounds.1]

/-! ## Uniform scaled total mass lower bound via Poisson summation -/

theorem class_scaled_sum_near_main :
    ∀ᶠ x : ℕ in atTop, ∀ d r : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log (2 + (x : ℝ)) →
      r < d ^ 2 → d ^ 2 ∣ r ^ 2 + 1 →
      |((classMod d : ℝ) * (classSmoothedCount (classMod d) (classRoot d r) fixedWindow (x : ℝ) 1).re) -
        fixedIntegral * (x : ℝ)| ≤ (x : ℝ) / 1000000 := by
  let C := shortPoissonConstant fixedWindow 2
  have hC : 0 ≤ C := shortPoissonConstant_nonneg fixedWindow 2
  have hlim : Tendsto (fun t : ℝ => C * (2 * (Real.log (2 + t)) ^ 2) ^ 4 / t ^ 3) atTop (nhds 0) := by
    have hlog : Tendsto (fun t : ℝ => (Real.log (2 + t)) ^ 8 / t) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 8 / u) atTop (nhds 0) := by
        simpa [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (8 : ℝ) zero_lt_one |>.tendsto_div_nhds_zero
      have hcomp := h1.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
      have hratio : Tendsto (fun t : ℝ => (2 + t) / t) atTop (nhds 1) := by
        have h2 : Tendsto (fun t : ℝ => 2 / t + 1) atTop (nhds (0 + 1)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
        rw [zero_add] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      simpa [mul_one, div_mul_div_cancel₀] using (hcomp.mul hratio).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have h2t : 2 + t ≠ 0 := by linarith
        dsimp only [Function.comp_apply, id_eq]
        field_simp [ht.ne', h2t])
    have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hprod := (hlog.mul hinv).const_mul (C * 16)
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
    ring
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 1000000 by norm_num))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hsmall] with x hx hsm
  intro d r hd hdlog hr hroot
  let q₀ := classMod d
  let r₀ := classRoot d r
  have hq₀ : 0 < q₀ := classMod_pos hd
  have hr₀ : r₀ < q₀ := classRoot_lt hr
  have hqroot : q₀ ∣ r₀ ^ 2 + 1 := classMod_dvd_classRoot_sq_add_one hroot
  have hx₀ : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hdisc := classSmoothedDiscrepancy_short_le hq₀ Nat.zero_lt_one hr₀ fixedWindow 2 hx₀
  have hcard1 : (branchRoots q₀ r₀ 1).card = 1 := branchRoots_card_one hq₀ hr₀ hqroot
  rw [hcard1, Nat.cast_one, mul_one, mul_one] at hdisc
  have hre_eq : (classSmoothedDiscrepancy q₀ r₀ fixedWindow (x : ℝ) 1).re =
      (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re - fixedIntegral * (x : ℝ) / (q₀ : ℝ) := by
    have h1 := hybridClassError_eq_discrepancy_re_of_coprime hq₀ Nat.zero_lt_one hr₀ hqroot
      (Nat.coprime_one_left q₀) fixedWindow fixedWindow_im (x : ℝ)
    rw [← h1]
    unfold hybridClassError hybridClassCount classMainScale fixedIntegral
    rw [ite_eq_left (Nat.coprime_one_left q₀)]
    have hrho1 : rho 1 = 1 := by rw [rho_eq_card]; decide
    rw [hrho1, Nat.cast_one, mul_one, div_one]
  have habs : |(classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re -
      fixedIntegral * (x : ℝ) / (q₀ : ℝ)| ≤ C * ((q₀ : ℝ) / (x : ℝ)) ^ 3 := by
    rw [← hre_eq]
    exact (Complex.abs_re_le_norm _).trans hdisc
  have hq₀pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hmul : |(q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re -
      fixedIntegral * (x : ℝ)| ≤ C * (q₀ : ℝ) ^ 4 / (x : ℝ) ^ 3 := by
    have heq : (q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re -
        fixedIntegral * (x : ℝ) =
        (q₀ : ℝ) * ((classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re -
          fixedIntegral * (x : ℝ) / (q₀ : ℝ)) := by
      field_simp [hq₀pos.ne']
    rw [heq, abs_mul, abs_of_pos hq₀pos]
    have := mul_le_mul_of_nonneg_left habs hq₀pos.le
    refine this.trans_eq ?_
    rw [div_pow]
    ring
  have hq₀_le : (q₀ : ℝ) ≤ 2 * (Real.log (2 + (x : ℝ))) ^ 2 := by
    have hsq : (d : ℝ) ^ 2 ≤ (Real.log (2 + (x : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hdlog 2
    have hcast : (q₀ : ℝ) = 2 * (d : ℝ) ^ 2 := by unfold q₀ classMod; push_cast; ring
    linarith
  have hq₀4 : (q₀ : ℝ) ^ 4 ≤ (2 * (Real.log (2 + (x : ℝ))) ^ 2) ^ 4 :=
    pow_le_pow_left₀ hq₀pos.le hq₀_le 4
  have hstep : C * (q₀ : ℝ) ^ 4 / (x : ℝ) ^ 3 ≤ C * (2 * (Real.log (2 + (x : ℝ))) ^ 2) ^ 4 / (x : ℝ) ^ 3 := by
    gcongr
  have h1 : C * (2 * (Real.log (2 + (x : ℝ))) ^ 2) ^ 4 / (x : ℝ) ^ 3 ≤ (x : ℝ) / 1000000 := by
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    nlinarith [hsm.le]
  exact hmul.trans (hstep.trans h1)

/-! ## Elementary helper bounds for the class Chebyshev decomposition -/

theorem rho_log_div_sum_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ p ∈ N.primesLE, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) + C := by
  obtain ⟨C, hC, hM⟩ := root_sieve_mertens_first
  refine ⟨C + 2 * (E₁ : ℝ), by linarith [E₁.nonneg], fun N hN => ?_⟩
  have h1 := (abs_sub_le_iff.mp (hM N hN)).1
  have hadj :
      (∑ p ∈ N.primesLE, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ N.primesLE, rootSievePrimeDensity p * Real.log (p : ℝ)) ≤ 2 * (E₁ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ p ∈ N.primesLE, ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ) -
            rootSievePrimeDensity p * Real.log (p : ℝ))
        ≤ ∑ p ∈ N.primesLE, 2 * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := (Nat.mem_primesLE.mp hp).2
          have h := rootSievePrimeDensity_log_adjustment hp'
          rw [abs_sub_comm] at h
          exact (le_abs_self _).trans h
      _ = 2 * ∑ p ∈ N.primesLE, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (E₁ : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hprod : ∑ p ∈ N.primesLE, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
              ∑ p ∈ N.primesLE, if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 :=
            Finset.sum_congr rfl fun p hp => (ite_eq_left (Nat.mem_primesLE.mp hp).2).symm
          rw [hprod]
          exact E₁.summable.sum_le_tsum _ (fun p _ => E₁.summand_nonneg p)
  linarith

theorem sum_prime_log_div_p_mul_sub_one_le_E1 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (E₁ : ℝ) := by
  have hprod : ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      ∑ p ∈ S, if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 :=
    Finset.sum_congr rfl fun p hp => (ite_eq_left (hS p hp)).symm
  rw [hprod]
  exact E₁.summable.sum_le_tsum _ (fun p _ => E₁.summand_nonneg p)

theorem geom_sum_inv_pow_Icc_one {p K : ℕ} (hp : 2 ≤ p) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k) ≤ 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hpm1]
  have htel : (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k) * ((p : ℝ) - 1) =
      1 - (1 : ℝ) / (p : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ m ih =>
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hnotmem, add_mul, ih]
      have hpm : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp0.ne'
      rw [pow_succ]
      field_simp [hpm, hp0.ne']
      ring
  rw [htel]
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) ^ K := by positivity
  linarith

theorem geom_sum_inv_pow_Icc_two {p K : ℕ} (hp : 2 ≤ p) :
    (∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hshift :
      (∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k) =
        (1 / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (p : ℝ) ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      field_simp [hp0.ne']
  rw [hshift]
  calc (1 / (p : ℝ)) * (∑ k ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (p : ℝ) ^ k)
      ≤ (1 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (geom_sum_inv_pow_Icc_one hp) (by positivity)
    _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp0.ne', hpm1.ne']

theorem factorization_sub_eq_sum_dvd {m p a K : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hK : m.factorization p ≤ K) :
    ((m.factorization p - a : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 K, if p ^ (a + k) ∣ m then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have hset : (Finset.Icc 1 K).filter (fun k => p ^ (a + k) ∣ m) =
      Finset.Icc 1 (m.factorization p - a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [hset, Nat.card_Icc]
  omega

theorem factorization_sub_one_eq_sum_dvd {m p K : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hK : m.factorization p ≤ K) :
    ((m.factorization p - 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ m then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have hset : (Finset.Icc 2 K).filter (fun k => p ^ k ∣ m) =
      Finset.Icc 2 (m.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [hset, Nat.card_Icc]
  omega

theorem primeFactors_card_le_log2 {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have h2pow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h2R : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by exact_mod_cast h2pow
  have hlog : Real.log ((2 : ℝ) ^ q.primeFactors.card) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by positivity) h2R
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

theorem factorization_two_sq_add_one_of_odd {n : ℕ} (hn : Odd n) :
    (n ^ 2 + 1).factorization 2 = 1 := by
  obtain ⟨t, rfl⟩ := hn
  have h2 : 2 ^ 1 ∣ (2 * t + 1) ^ 2 + 1 := ⟨2 * t ^ 2 + 2 * t + 1, by ring⟩
  have h4 : ¬ 2 ^ 2 ∣ (2 * t + 1) ^ 2 + 1 := by
    rintro ⟨k, hk⟩
    have : (2 * t + 1) ^ 2 + 1 = 4 * (t ^ 2 + t) + 2 := by ring
    omega
  have hge : 1 ≤ ((2 * t + 1) ^ 2 + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2
  have hlt : ¬ 2 ≤ ((2 * t + 1) ^ 2 + 1).factorization 2 := by
    intro hle
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  omega

theorem factorization_le_log2 {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    m.factorization p ≤ Nat.log 2 m := by
  have hpow : 2 ^ m.factorization p ≤ m := by
    calc 2 ^ m.factorization p
        ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
      _ ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
  exact Nat.le_log_of_pow_le (by norm_num) hpow

theorem classSmoothedCount_one_eq_sum_W {q₀ r₀ x : ℕ} (hr₀ : r₀ < q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1)
    (hx : 0 < x) :
    (q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re =
      ∑ n ∈ Finset.Ioc x (2 * x),
        (if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0) := by
  rw [classSmoothedCount_eq_nat_block q₀ r₀ hr₀ fixedWindow hx 1 fixedWindow_support,
      Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hmod : n % q₀ = r₀
  · have hdvd : q₀ ∣ n ^ 2 + 1 := by
      have hme : n ≡ r₀ [MOD q₀] := by
        change n % q₀ = r₀ % q₀
        rw [hmod, Nat.mod_eq_of_lt hr₀]
      exact (Nat.ModEq.dvd_iff ((hme.pow 2).add_right 1) dvd_rfl).mpr hroot
    simp [hmod, hdvd]
  · simp [hmod]

theorem classSmoothedCount_prime_eq_sum_W {q₀ r₀ x p : ℕ} (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) (hx : 0 < x) (hcop : p.Coprime q₀) :
    (q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re =
      ∑ n ∈ Finset.Ioc x (2 * x),
        if p ∣ n ^ 2 + 1 then
          (if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0)
        else 0 := by
  rw [classSmoothedCount_eq_nat_block q₀ r₀ hr₀ fixedWindow hx p fixedWindow_support,
      Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hmod : n % q₀ = r₀
  · have hq_dvd : q₀ ∣ n ^ 2 + 1 := by
      have hme : n ≡ r₀ [MOD q₀] := by
        change n % q₀ = r₀ % q₀
        rw [hmod, Nat.mod_eq_of_lt hr₀]
      exact (Nat.ModEq.dvd_iff ((hme.pow 2).add_right 1) dvd_rfl).mpr hroot
    by_cases hpd : p ∣ n ^ 2 + 1
    · have hboth : q₀ * p ∣ n ^ 2 + 1 := hcop.symm.mul_dvd_of_dvd_of_dvd hq_dvd hpd
      simp [hmod, hpd, hboth]
    · have hnb : ¬ q₀ * p ∣ n ^ 2 + 1 := fun h => hpd ((dvd_mul_left p q₀).trans h)
      simp [hmod, hpd, hnb]
  · simp [hmod]

/-! ## Component bounds (A), (B), (D1), (D2) for the class Chebyshev lower bound -/

set_option maxHeartbeats 600000 in
theorem class_div_q0_mass_upper {q₀ r₀ x : ℕ} (hq₀ : 0 < q₀) (hr₀ : r₀ < q₀)
    (hq2 : 2 ∣ q₀) (hr2 : Odd r₀) (hq4 : ¬ 4 ∣ q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1) (hx : 1 ≤ x) :
    let W : ℕ → ℝ := fun n =>
      if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0
    (∑ n ∈ Finset.Ioc x (2 * x),
      W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ q₀),
        ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      (∑ n ∈ Finset.Ioc x (2 * x), W n) * Real.log (q₀ : ℝ) +
        2 * (x : ℝ) * (q₀.primeFactors.card : ℝ) +
        2 * (q₀ : ℝ) * (q₀.primeFactors.card : ℝ) * ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) *
          Real.log (q₀ : ℝ) := by
  intro W
  let K := Nat.log 2 (4 * x ^ 2 + 1)
  have hWnn (n : ℕ) : 0 ≤ W n := by
    dsimp only [W]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg q₀) (fixedWindow_re_mem_unit _).1
    · exact le_rfl
  have hWle (n : ℕ) : W n ≤ if n % q₀ = r₀ then (q₀ : ℝ) else 0 := by
    dsimp only [W]
    split_ifs
    · have h1 := (fixedWindow_re_mem_unit ((n : ℝ) / (x : ℝ))).2
      nlinarith [show (0 : ℝ) ≤ (q₀ : ℝ) from Nat.cast_nonneg q₀]
    · exact le_rfl
  have hq2fac : q₀.factorization 2 = 1 := by
    have hge : 1 ≤ q₀.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hq₀.ne').mp (by simpa using hq2)
    have hlt : ¬ 2 ≤ q₀.factorization 2 := fun hle =>
      hq4 ((Nat.prime_two.pow_dvd_iff_le_factorization hq₀.ne').mpr hle)
    omega
  have hnode (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
      W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ q₀),
        ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ) ≤
      W n * Real.log (q₀ : ℝ) +
        W n * ∑ p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2),
          (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    by_cases hmod : n % q₀ = r₀
    · have hq_dvd : q₀ ∣ n ^ 2 + 1 := by
        have hme : n ≡ r₀ [MOD q₀] := by
          change n % q₀ = r₀ % q₀
          rw [hmod, Nat.mod_eq_of_lt hr₀]
        exact (Nat.ModEq.dvd_iff ((hme.pow 2).add_right 1) dvd_rfl).mpr hroot
      have hn_odd : Odd n := by
        have hmod2 : n % 2 = r₀ % 2 := ((Nat.mod_modEq n q₀).of_dvd hq2).symm.trans (by
          have : n % q₀ ≡ r₀ [MOD 2] := by rw [hmod]
          exact this)
        rw [Nat.odd_iff] at hr2 ⊢
        omega
      have hfac_ge (p : ℕ) : q₀.factorization p ≤ (n ^ 2 + 1).factorization p :=
        Nat.factorization_le_iff_dvd hq₀.ne' (by positivity) |>.mpr hq_dvd p
      have hpf_eq : (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => p ∣ q₀) = q₀.primeFactors := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hp, _, _⟩, hpd⟩; exact ⟨hp, hpd, hq₀.ne'⟩
        · rintro ⟨hp, hpd, _⟩; exact ⟨⟨hp, hpd.trans hq_dvd, by positivity⟩, hpd⟩
      rw [hpf_eq, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hWnn n)
      have hlogq : Real.log (q₀ : ℝ) = ∑ p ∈ q₀.primeFactors,
          (q₀.factorization p : ℝ) * Real.log (p : ℝ) := by
        have h := Real.log_nat_eq_sum_factorization q₀
        simp only [Finsupp.sum, Nat.support_factorization] at h
        exact h
      rw [hlogq]
      have hsplit : ∑ p ∈ q₀.primeFactors,
            ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ) =
          (∑ p ∈ q₀.primeFactors, (q₀.factorization p : ℝ) * Real.log (p : ℝ)) +
          (∑ p ∈ q₀.primeFactors,
            (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [Nat.cast_sub (hfac_ge p)]
        ring
      rw [hsplit]
      refine add_le_add le_rfl ?_
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp2 : p = 2
      · subst hp2
        rw [factorization_two_sq_add_one_of_odd hn_odd, hq2fac]
        simp
      · simp [hp2]
    · have hW0 : W n = 0 := by simp [W, hmod]
      simp [hW0]
  have hstep1 :
      (∑ n ∈ Finset.Ioc x (2 * x),
        W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ q₀),
          ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      (∑ n ∈ Finset.Ioc x (2 * x), W n) * Real.log (q₀ : ℝ) +
        ∑ p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2),
          (∑ n ∈ Finset.Ioc x (2 * x),
            W n * (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ)) *
            Real.log (p : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), (W n * Real.log (q₀ : ℝ) +
              W n * ∑ p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2),
                (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          exact hnode n hn
      _ = (∑ n ∈ Finset.Ioc x (2 * x), W n) * Real.log (q₀ : ℝ) +
          ∑ n ∈ Finset.Ioc x (2 * x), ∑ p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2),
            W n * ((((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro n _; rw [Finset.mul_sum]
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n _; ring
  refine hstep1.trans ?_
  have hinner (p : ℕ) (hp : p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2)) :
      (∑ n ∈ Finset.Ioc x (2 * x),
        W n * (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
      2 * (x : ℝ) + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ) := by
    obtain ⟨hpf, hp2⟩ := Finset.mem_filter.mp hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpdvd : p ∣ q₀ := Nat.dvd_of_mem_primeFactors hpf
    have hple : (p : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.le_of_dvd hq₀ hpdvd
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (q₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpPrime.pos) hple
    have hswap :
        (∑ n ∈ Finset.Ioc x (2 * x),
          W n * (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 K,
          ∑ n ∈ Finset.Ioc x (2 * x),
            if p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1 then W n else 0 := by
      have hterm (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
          W n * (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ) =
            ∑ k ∈ Finset.Icc 1 K,
              if p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1 then W n else 0 := by
        have hleK : (n ^ 2 + 1).factorization p ≤ K := by
          have hn2 : n ≤ 2 * x := (Finset.mem_Ioc.mp hn).2
          have hsq : n ^ 2 + 1 ≤ 4 * x ^ 2 + 1 := by nlinarith
          exact (factorization_le_log2 (by positivity) hpPrime).trans (Nat.log_mono_right hsq)
        rw [factorization_sub_eq_sum_dvd (by positivity) hpPrime hleK, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hswap]
    have hfib (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
        (∑ n ∈ Finset.Ioc x (2 * x),
          if p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1 then W n else 0) ≤
        2 * (x : ℝ) / (p : ℝ) ^ k + 2 * (q₀ : ℝ) := by
      have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
      have h1 : (∑ n ∈ Finset.Ioc x (2 * x),
            if p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1 then W n else 0) ≤
          ∑ n ∈ (Finset.Ioc x (2 * x)).filter
              (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1), (q₀ : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro n _
        by_cases h1 : p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1
        · by_cases h2 : n % q₀ = r₀
          · simp only [h1, h2, and_self, ↓reduceIte]
            simpa [h2] using hWle n
          · simp [W, h1, h2]
        · simp [h1]
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc := class_prime_pow_fiber_sum_le hq₀ hr₀ hpPrime hp2 hkpos (x := x)
      have hcR : (((Finset.Ioc x (2 * x)).filter
          (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1)).card : ℝ) ≤
          2 * ((x / (q₀ * p ^ k) : ℕ) : ℝ) + 2 := by
        have h' : (((Finset.Ioc x (2 * x)).filter
            (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1)).card : ℝ) ≤
            ((2 * (x / (q₀ * p ^ k) + 1) : ℕ) : ℝ) := by exact_mod_cast hc
        push_cast at h'
        linarith
      have hdiv : ((x / (q₀ * p ^ k) : ℕ) : ℝ) ≤ (x : ℝ) / ((q₀ : ℝ) * (p : ℝ) ^ k) := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) * (p : ℝ) ^ k := by
          have : 0 < p := hpPrime.pos; positivity
        rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self x (q₀ * p ^ k)
      have hq0pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
      calc _ ≤ _ := h1
        _ ≤ (2 * ((x / (q₀ * p ^ k) : ℕ) : ℝ) + 2) * (q₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hcR hq0pos.le
        _ ≤ (2 * ((x : ℝ) / ((q₀ : ℝ) * (p : ℝ) ^ k)) + 2) * (q₀ : ℝ) := by
            gcongr
        _ = 2 * (x : ℝ) / (p : ℝ) ^ k + 2 * (q₀ : ℝ) := by
            field_simp [hq0pos.ne']
    have hsum_k :
        (∑ k ∈ Finset.Icc 1 K,
          ∑ n ∈ Finset.Ioc x (2 * x),
            if p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1 then W n else 0) ≤
        2 * (x : ℝ) / ((p : ℝ) - 1) + 2 * (q₀ : ℝ) * (K : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 K, (2 * (x : ℝ) / (p : ℝ) ^ k + 2 * (q₀ : ℝ)) :=
            Finset.sum_le_sum hfib
        _ = 2 * (x : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k) +
              (K : ℝ) * (2 * (q₀ : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ 2 * (x : ℝ) * (1 / ((p : ℝ) - 1)) + (K : ℝ) * (2 * (q₀ : ℝ)) := by
            gcongr; exact geom_sum_inv_pow_Icc_one hpPrime.two_le
        _ = 2 * (x : ℝ) / ((p : ℝ) - 1) + 2 * (q₀ : ℝ) * (K : ℝ) := by ring
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hlog_div : Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.two_le
        linarith
      rw [div_le_one hpm1]
      exact Real.log_le_sub_one_of_pos (by exact_mod_cast hpPrime.pos)
    calc _ ≤ (2 * (x : ℝ) / ((p : ℝ) - 1) + 2 * (q₀ : ℝ) * (K : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_k hlogp_nn
      _ = 2 * (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            2 * (q₀ : ℝ) * (K : ℝ) * Real.log (p : ℝ) := by ring
      _ ≤ 2 * (x : ℝ) * 1 + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ) := by
          gcongr
      _ = 2 * (x : ℝ) + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ) := by ring
  have hsum_p :
      (∑ p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2),
        (∑ n ∈ Finset.Ioc x (2 * x),
          W n * (((n ^ 2 + 1).factorization p - q₀.factorization p : ℕ) : ℝ)) *
          Real.log (p : ℝ)) ≤
      2 * (x : ℝ) * (q₀.primeFactors.card : ℝ) +
        2 * (q₀ : ℝ) * (q₀.primeFactors.card : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ) := by
    calc _ ≤ ∑ _p ∈ q₀.primeFactors.filter (fun p : ℕ => p ≠ 2),
              (2 * (x : ℝ) + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = ((q₀.primeFactors.filter (fun p : ℕ => p ≠ 2)).card : ℝ) *
            (2 * (x : ℝ) + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q₀.primeFactors.card : ℝ) *
            (2 * (x : ℝ) + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ)) := by
          have hcle : ((q₀.primeFactors.filter (fun p : ℕ => p ≠ 2)).card : ℝ) ≤
              (q₀.primeFactors.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
          have hnn : 0 ≤ 2 * (x : ℝ) + 2 * (q₀ : ℝ) * (K : ℝ) * Real.log (q₀ : ℝ) := by
            have := Real.log_natCast_nonneg q₀; positivity
          exact mul_le_mul_of_nonneg_right hcle hnn
      _ = _ := by ring
  linarith

theorem class_small_prime_pow_excess_upper {q₀ r₀ x B : ℕ} (hq₀ : 0 < q₀) (hr₀ : r₀ < q₀)
    (hq2 : 2 ∣ q₀) (hx : 1 ≤ x) :
    let W : ℕ → ℝ := fun n =>
      if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0
    (∑ n ∈ Finset.Ioc x (2 * x),
      W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      2 * (x : ℝ) * (E₁ : ℝ) +
        2 * (q₀ : ℝ) * ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) * (B : ℝ) * Real.log (B : ℝ) := by
  intro W
  let K := Nat.log 2 (4 * x ^ 2 + 1)
  let Pset := B.primesLE.filter (fun p => ¬ p ∣ q₀)
  have hWnn (n : ℕ) : 0 ≤ W n := by
    dsimp only [W]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg q₀) (fixedWindow_re_mem_unit _).1
    · exact le_rfl
  have hWle (n : ℕ) : W n ≤ if n % q₀ = r₀ then (q₀ : ℝ) else 0 := by
    dsimp only [W]
    split_ifs
    · have h1 := (fixedWindow_re_mem_unit ((n : ℝ) / (x : ℝ))).2
      nlinarith [show (0 : ℝ) ≤ (q₀ : ℝ) from Nat.cast_nonneg q₀]
    · exact le_rfl
  have hsub (n : ℕ) : (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B) ⊆ Pset := by
    intro p hp
    obtain ⟨hpf, hnd, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hpf⟩, hnd⟩
  have hstep1 :
      (∑ n ∈ Finset.Ioc x (2 * x),
        W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      ∑ p ∈ Pset,
        (∑ n ∈ Finset.Ioc x (2 * x),
          W n * (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc x (2 * x),
              W n * ∑ p ∈ Pset,
                (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          apply mul_le_mul_of_nonneg_left _ (hWnn n)
          exact Finset.sum_le_sum_of_subset_of_nonneg (hsub n)
            (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
      _ = ∑ n ∈ Finset.Ioc x (2 * x), ∑ p ∈ Pset,
            W n * ((((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          apply Finset.sum_congr rfl; intro n _; rw [Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n _; ring
  refine hstep1.trans ?_
  have hinner (p : ℕ) (hp : p ∈ Pset) :
      (∑ n ∈ Finset.Ioc x (2 * x),
        W n * (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
      2 * (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
        2 * (q₀ : ℝ) * (K : ℝ) * Real.log (B : ℝ) := by
    obtain ⟨hpB, hnd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpleB, hpPrime⟩ := Nat.mem_primesLE.mp hpB
    have hp2 : p ≠ 2 := fun h => hnd (h ▸ hq2)
    have hqfac0 : q₀.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpPrime.pos) (by exact_mod_cast hpleB)
    have hswap :
        (∑ n ∈ Finset.Ioc x (2 * x),
          W n * (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 2 K,
          ∑ n ∈ Finset.Ioc x (2 * x), if p ^ k ∣ n ^ 2 + 1 then W n else 0 := by
      have hterm (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
          W n * (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) =
            ∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ n ^ 2 + 1 then W n else 0 := by
        have hleK : (n ^ 2 + 1).factorization p ≤ K := by
          have hn2 : n ≤ 2 * x := (Finset.mem_Ioc.mp hn).2
          have hsq : n ^ 2 + 1 ≤ 4 * x ^ 2 + 1 := by nlinarith
          exact (factorization_le_log2 (by positivity) hpPrime).trans (Nat.log_mono_right hsq)
        rw [factorization_sub_one_eq_sum_dvd (by positivity) hpPrime hleK, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hswap]
    have hfib (k : ℕ) (hk : k ∈ Finset.Icc 2 K) :
        (∑ n ∈ Finset.Ioc x (2 * x), if p ^ k ∣ n ^ 2 + 1 then W n else 0) ≤
          2 * (x : ℝ) / (p : ℝ) ^ k + 2 * (q₀ : ℝ) := by
      have hkpos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      have h1 : (∑ n ∈ Finset.Ioc x (2 * x), if p ^ k ∣ n ^ 2 + 1 then W n else 0) ≤
          ∑ n ∈ (Finset.Ioc x (2 * x)).filter
              (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1), (q₀ : ℝ) := by
        rw [hqfac0, zero_add, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro n _
        by_cases h1 : p ^ k ∣ n ^ 2 + 1
        · by_cases h2 : n % q₀ = r₀
          · simp only [h1, h2, and_self, ↓reduceIte]
            simpa [h2] using hWle n
          · simp [W, h1, h2]
        · simp [h1]
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc := class_prime_pow_fiber_sum_le hq₀ hr₀ hpPrime hp2 hkpos (x := x)
      have hcR : (((Finset.Ioc x (2 * x)).filter
          (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1)).card : ℝ) ≤
          2 * ((x / (q₀ * p ^ k) : ℕ) : ℝ) + 2 := by
        have h' : (((Finset.Ioc x (2 * x)).filter
            (fun n => n % q₀ = r₀ ∧ p ^ (q₀.factorization p + k) ∣ n ^ 2 + 1)).card : ℝ) ≤
            ((2 * (x / (q₀ * p ^ k) + 1) : ℕ) : ℝ) := by exact_mod_cast hc
        push_cast at h'; linarith
      have hdiv : ((x / (q₀ * p ^ k) : ℕ) : ℝ) ≤ (x : ℝ) / ((q₀ : ℝ) * (p : ℝ) ^ k) := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) * (p : ℝ) ^ k := by
          have : 0 < p := hpPrime.pos; positivity
        rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self x (q₀ * p ^ k)
      have hq0pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
      calc _ ≤ _ := h1
        _ ≤ (2 * ((x / (q₀ * p ^ k) : ℕ) : ℝ) + 2) * (q₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hcR hq0pos.le
        _ ≤ (2 * ((x : ℝ) / ((q₀ : ℝ) * (p : ℝ) ^ k)) + 2) * (q₀ : ℝ) := by gcongr
        _ = 2 * (x : ℝ) / (p : ℝ) ^ k + 2 * (q₀ : ℝ) := by field_simp [hq0pos.ne']
    have hcard_Icc : ((Finset.Icc 2 K).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show K + 1 - 2 ≤ K by omega)
    have hsum_k :
        (∑ k ∈ Finset.Icc 2 K,
          ∑ n ∈ Finset.Ioc x (2 * x), if p ^ k ∣ n ^ 2 + 1 then W n else 0) ≤
        2 * (x : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) + 2 * (q₀ : ℝ) * (K : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 2 K, (2 * (x : ℝ) / (p : ℝ) ^ k + 2 * (q₀ : ℝ)) :=
            Finset.sum_le_sum hfib
        _ = 2 * (x : ℝ) * (∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k) +
              ((Finset.Icc 2 K).card : ℝ) * (2 * (q₀ : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ 2 * (x : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) + (K : ℝ) * (2 * (q₀ : ℝ)) := by
            gcongr; exact geom_sum_inv_pow_Icc_two hpPrime.two_le
        _ = 2 * (x : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) + 2 * (q₀ : ℝ) * (K : ℝ) := by ring
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    calc _ ≤ (2 * (x : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) + 2 * (q₀ : ℝ) * (K : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_k hlogp_nn
      _ = 2 * (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
            2 * (q₀ : ℝ) * (K : ℝ) * Real.log (p : ℝ) := by ring
      _ ≤ 2 * (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
            2 * (q₀ : ℝ) * (K : ℝ) * Real.log (B : ℝ) := by gcongr
  calc _ ≤ ∑ p ∈ Pset,
            (2 * (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
              2 * (q₀ : ℝ) * (K : ℝ) * Real.log (B : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = 2 * (x : ℝ) * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
          (Pset.card : ℝ) * (2 * (q₀ : ℝ) * (K : ℝ) * Real.log (B : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (x : ℝ) * (E₁ : ℝ) +
          (B : ℝ) * (2 * (q₀ : ℝ) * (K : ℝ) * Real.log (B : ℝ)) := by
        have hPprime : ∀ p ∈ Pset, p.Prime := fun p hp =>
          (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        have hPcard : (Pset.card : ℝ) ≤ (B : ℝ) := by
          have h1 : Pset.card ≤ B.primesLE.card := Finset.card_filter_le _ _
          have h2 : B.primesLE.card ≤ (Finset.Ioc 0 B).card := by
            rw [Nat.primesLE_eq_filter_Ioc_zero]
            exact Finset.card_filter_le _ _
          rw [Nat.card_Ioc, Nat.sub_zero] at h2
          exact_mod_cast h1.trans h2
        have hE := sum_prime_log_div_p_mul_sub_one_le_E1 Pset hPprime
        have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
        gcongr
    _ = 2 * (x : ℝ) * (E₁ : ℝ) +
          2 * (q₀ : ℝ) * (K : ℝ) * (B : ℝ) * Real.log (B : ℝ) := by ring

theorem class_large_prime_pow_excess_upper {q₀ r₀ x B : ℕ} (hx : 5 ≤ x) :
    let W : ℕ → ℝ := fun n =>
      if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0
    (∑ n ∈ Finset.Ioc x (2 * x),
      W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      12 * ((((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ)) * (q₀ : ℝ) * Real.log (x : ℝ) := by
  intro W
  let M := (4 * x ^ 2 + 1) / (B + 1) ^ 2
  let Bad := (Finset.Ioc x (2 * x)).filter (fun n =>
    ∃ p ∈ (n ^ 2 + 1).primeFactors, B < p ∧ 2 ≤ (n ^ 2 + 1).factorization p)
  have hWle (n : ℕ) : W n ≤ (q₀ : ℝ) := by
    dsimp only [W]
    split_ifs
    · have h1 := (fixedWindow_re_mem_unit ((n : ℝ) / (x : ℝ))).2
      nlinarith [show (0 : ℝ) ≤ (q₀ : ℝ) from Nat.cast_nonneg q₀]
    · exact Nat.cast_nonneg q₀
  have hWnn (n : ℕ) : 0 ≤ W n := by
    dsimp only [W]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg q₀) (fixedWindow_re_mem_unit _).1
    · exact le_rfl
  have hBad_sub : Bad ⊆ (Finset.Icc 1 M).biUnion (fun m =>
      (Finset.Ioc x (2 * x)).filter (fun n => ∃ p : ℕ, n ^ 2 + 1 = m * p ^ 2)) := by
    intro n hn
    obtain ⟨hnI, p, hpf, hpB, hfac2⟩ := Finset.mem_filter.mp hn
    have hpPrime := Nat.prime_of_mem_primeFactors hpf
    have hp2dvd : p ^ 2 ∣ n ^ 2 + 1 :=
      (hpPrime.pow_dvd_iff_le_factorization (by positivity)).mpr hfac2
    obtain ⟨m, hm⟩ := hp2dvd
    have hm_pos : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have hm_le : m ≤ M := by
      have hn2 : n ≤ 2 * x := (Finset.mem_Ioc.mp hnI).2
      have hsq : m * (B + 1) ^ 2 ≤ 4 * x ^ 2 + 1 := by
        have h1 : (B + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc m * (B + 1) ^ 2 ≤ m * p ^ 2 := Nat.mul_le_mul_left m h1
          _ = n ^ 2 + 1 := by rw [mul_comm, ← hm]
          _ ≤ 4 * x ^ 2 + 1 := by nlinarith
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hsq
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
      Finset.mem_filter.mpr ⟨hnI, p, by rw [hm, mul_comm]⟩⟩
  have hBad_card : Bad.card ≤ 3 * M := by
    calc Bad.card
        ≤ ((Finset.Icc 1 M).biUnion (fun m =>
            (Finset.Ioc x (2 * x)).filter (fun n => ∃ p : ℕ, n ^ 2 + 1 = m * p ^ 2))).card :=
          Finset.card_le_card hBad_sub
      _ ≤ ∑ m ∈ Finset.Icc 1 M,
            ((Finset.Ioc x (2 * x)).filter (fun n => ∃ p : ℕ, n ^ 2 + 1 = m * p ^ 2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.Icc 1 M, 3 :=
          Finset.sum_le_sum fun m hm =>
            pell_block_card_le_three (Finset.mem_Icc.mp hm).1 (show 1 ≤ x by omega)
      _ = 3 * M := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, mul_comm]
  have hterm_le (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
      W n * (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      if n ∈ Bad then (q₀ : ℝ) * (4 * Real.log (x : ℝ)) else 0 := by
    by_cases hnBad : n ∈ Bad
    · rw [ite_eq_left hnBad]
      have hsum_log :
          (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
          4 * Real.log (x : ℝ) := by
        calc _ ≤ ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
                  ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ) := by
              apply Finset.sum_le_sum
              intro p _
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1)
                (Real.log_natCast_nonneg p)
          _ ≤ ∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ),
                  ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
          _ = Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
              have h := Real.log_nat_eq_sum_factorization (n ^ 2 + 1)
              simp only [Finsupp.sum, Nat.support_factorization] at h
              exact h.symm
          _ ≤ 4 * Real.log (x : ℝ) := by
              have hn2 : n ≤ 2 * x := (Finset.mem_Ioc.mp hn).2
              have hle : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ (x : ℝ) ^ 4 := by
                have hx5 : (5 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
                have hnR : (n : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hn2
                push_cast
                nlinarith [sq_nonneg ((x : ℝ) - 5)]
              have h1 := Real.log_le_log (by positivity) hle
              rw [Real.log_pow] at h1
              simpa using h1
      have hnn : 0 ≤ ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
      exact mul_le_mul (hWle n) hsum_log hnn (Nat.cast_nonneg q₀)
    · rw [ite_eq_right hnBad]
      have hzero : (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hpf, hpB⟩ := Finset.mem_filter.mp hp
        have hlt2 : ¬ 2 ≤ (n ^ 2 + 1).factorization p := fun h2 =>
          hnBad (Finset.mem_filter.mpr ⟨hn, p, hpf, hpB, h2⟩)
        have hsub0 : (n ^ 2 + 1).factorization p - 1 = 0 := by omega
        simp [hsub0]
      rw [hzero, mul_zero]
  calc _ ≤ ∑ n ∈ Finset.Ioc x (2 * x),
            if n ∈ Bad then (q₀ : ℝ) * (4 * Real.log (x : ℝ)) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = (Bad.card : ℝ) * ((q₀ : ℝ) * (4 * Real.log (x : ℝ))) := by
        rw [← Finset.sum_filter]
        have hEq : (Finset.Ioc x (2 * x)).filter (fun n => n ∈ Bad) = Bad := by
          ext n; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => (Finset.mem_filter.mp h).1
        rw [hEq, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (M : ℝ)) * ((q₀ : ℝ) * (4 * Real.log (x : ℝ))) := by
        have hBR : (Bad.card : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hBad_card
        have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
        gcongr
    _ = 12 * (M : ℝ) * (q₀ : ℝ) * Real.log (x : ℝ) := by ring

/-! ## Final uniform Chebyshev lower bound for primeMass in residue classes -/

set_option maxHeartbeats 1200000 in
theorem class_primeMass_lower_of_strip_upper :
    ∀ᶠ x : ℕ in atTop, ∀ d r : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log (2 + (x : ℝ)) →
      r < d ^ 2 → d ^ 2 ∣ r ^ 2 + 1 →
      let q₀ := classMod d
      let r₀ := classRoot d r
      let W : ℕ → ℝ := fun n =>
        if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0
      (∑ p ∈ (Finset.Ioc (⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊) x).filter Nat.Prime,
        ((q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re) * Real.log (p : ℝ)) ≤
        (1 / 1000000) * fixedIntegral * (x : ℝ) * Real.log (x : ℝ) →
      (1 - 1 / 100000) * fixedIntegral * (x : ℝ) * Real.log (x : ℝ) ≤
        primeMass x W (fun _ => True) := by
  obtain ⟨CM, hCM, hMertens⟩ := rho_log_div_sum_upper
  let Cpois := shortPoissonConstant fixedWindow 2
  have hCpois : 0 ≤ Cpois := shortPoissonConstant_nonneg fixedWindow 2
  have hlim_err : Tendsto (fun t : ℝ =>
      (3 * Real.log (2 * (Real.log (2 + t)) ^ 2) +
       4 * (Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log 2) +
       2 * (2 * (Real.log (2 + t)) ^ 2) * (Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log 2) *
         (Real.log (5 * t ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + t)) ^ 2) / t +
       fixedIntegral * CM +
       32 * Cpois * (Real.log (2 + t)) ^ 8 / (Real.log t) ^ 15 +
       2 * (E₁ : ℝ) +
       4 * (Real.log (2 + t)) ^ 2 * (Real.log (5 * t ^ 2) / Real.log 2) / (Real.log t) ^ 4 +
       120 * (Real.log t) ^ 11 * (Real.log (2 + t)) ^ 2 / t) / Real.log t) atTop (nhds 0) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogt : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hlog2t : Tendsto (fun t : ℝ => Real.log (2 + t)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    have hratio2t : Tendsto (fun t : ℝ => Real.log (2 + t) / Real.log t) atTop (nhds 1) := by
      have h1 : Tendsto (fun t : ℝ => Real.log ((2 + t) / t) / Real.log t) atTop (nhds 0) := by
        have hq : Tendsto (fun t : ℝ => (2 + t) / t) atTop (nhds 1) := by
          have h2 : Tendsto (fun t : ℝ => 2 / t + 1) atTop (nhds (0 + 1)) :=
            (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
          rw [zero_add] at h2
          refine h2.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp [ht.ne']
        have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hq
        rw [Real.log_one] at hl
        exact hl.div_atTop hlogt
      have hadd := h1.add tendsto_const_nhds (b := (1 : ℝ))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
      rw [Real.log_div (by linarith) (by linarith)]
      field_simp [hlog_ne]
      ring
    have hloglog : Tendsto (fun t : ℝ => Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log t) atTop (nhds 0) := by
      have hsub : Tendsto (fun u : ℝ => Real.log (2 * u ^ 2) / u) atTop (nhds 0) := by
        have h2 : Tendsto (fun u : ℝ => (Real.log 2 + 2 * Real.log u) / u) atTop (nhds 0) := by
          have ha : Tendsto (fun u : ℝ => Real.log 2 / u) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hlu : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) := by
            simpa [Real.rpow_one] using
              (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero
          have hb : Tendsto (fun u : ℝ => 2 * (Real.log u / u)) atTop (nhds (2 * 0)) :=
            hlu.const_mul 2
          rw [mul_zero] at hb
          simpa [add_div, mul_div_assoc] using ha.add hb
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hu.ne'), Real.log_pow]
        push_cast; ring
      have hc := (hsub.comp hlog2t).mul hratio2t
      rw [zero_mul] at hc
      refine hc.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have h2t : Real.log (2 + t) ≠ 0 := (Real.log_pos (by linarith)).ne'
      dsimp only [Function.comp_apply]
      field_simp [h2t]
    have hpow_div (k : ℕ) : Tendsto (fun t : ℝ => (Real.log t) ^ k / t) atTop (nhds 0) := by
      simpa [Real.rpow_natCast, Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have h1 : Tendsto (fun t : ℝ => 3 * Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log t) atTop (nhds 0) := by
      simpa [mul_div_assoc] using hloglog.const_mul 3
    have h2 : Tendsto (fun t : ℝ => 4 * (Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log 2) / Real.log t) atTop (nhds 0) := by
      have := hloglog.const_mul (4 / Real.log 2)
      rw [mul_zero] at this
      refine this.congr' (Filter.Eventually.of_forall fun t => by ring)
    have h3 : Tendsto (fun t : ℝ =>
        2 * (2 * (Real.log (2 + t)) ^ 2) * (Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log 2) *
          (Real.log (5 * t ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + t)) ^ 2) / t / Real.log t) atTop (nhds 0) := by
      have hbound : Tendsto (fun t : ℝ => (5000 / (Real.log 2) ^ 2) * ((Real.log t) ^ 8 / t)) atTop (nhds 0) := by
        simpa using (hpow_div 8).const_mul (5000 / (Real.log 2) ^ 2)
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have h2t : 1 < Real.log (2 + t) := by
          have : Real.exp 1 < 2 + t := by linarith [Real.exp_one_lt_d9]
          exact (Real.lt_log_iff_exp_lt (by linarith)).mpr this
        have hll : 0 < Real.log (2 * (Real.log (2 + t)) ^ 2) :=
          Real.log_pos (by nlinarith)
        have h5 : 0 < Real.log (5 * t ^ 2) := Real.log_pos (by nlinarith)
        positivity
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 1 < Real.log t := by
          have : Real.exp 1 < t := by linarith [Real.exp_one_lt_d9]
          exact (Real.lt_log_iff_exp_lt (by linarith)).mpr this
        have h2t_le : Real.log (2 + t) ≤ 2 * Real.log t := by
          have : 2 + t ≤ t ^ 2 := by nlinarith
          have := Real.log_le_log (by linarith) this
          rw [Real.log_pow] at this; push_cast at this; linarith
        have h2t_pos : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
        have hll_le : Real.log (2 * (Real.log (2 + t)) ^ 2) ≤ 2 * (Real.log (2 + t)) ^ 2 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have h5_le : Real.log (5 * t ^ 2) ≤ 4 * Real.log t := by
          have h5t2 : 5 * t ^ 2 ≤ t ^ 4 := by
            have h2 : 5 ≤ t ^ 2 := by nlinarith
            nlinarith [sq_nonneg t]
          have := Real.log_le_log (by positivity) h5t2
          rw [Real.log_pow] at this; push_cast at this; linarith
        have hll_nn : 0 ≤ Real.log (2 * (Real.log (2 + t)) ^ 2) :=
          Real.log_nonneg (by
            have : 1 < Real.log (2 + t) := hlt.trans_le (Real.log_le_log (by linarith) (by linarith))
            nlinarith)
        have h5_nn : 0 ≤ Real.log (5 * t ^ 2) := Real.log_nonneg (by nlinarith)
        have hsq : (Real.log (2 + t)) ^ 2 ≤ 4 * (Real.log t) ^ 2 := by nlinarith
        have hll_le2 : Real.log (2 * (Real.log (2 + t)) ^ 2) ≤ 8 * (Real.log t) ^ 2 := by linarith
        have hnum : 2 * (2 * (Real.log (2 + t)) ^ 2) * (Real.log (2 * (Real.log (2 + t)) ^ 2)) *
            (Real.log (5 * t ^ 2)) * Real.log (2 * (Real.log (2 + t)) ^ 2) ≤
            5000 * (Real.log t) ^ 9 := by
          have hA : 2 * (2 * (Real.log (2 + t)) ^ 2) ≤ 16 * (Real.log t) ^ 2 := by linarith
          have hB : Real.log (2 * (Real.log (2 + t)) ^ 2) * Real.log (2 * (Real.log (2 + t)) ^ 2) ≤
              64 * (Real.log t) ^ 4 := by nlinarith
          have hlt0 : 0 < Real.log t := by linarith
          have hAB : (2 * (2 * (Real.log (2 + t)) ^ 2)) *
              (Real.log (2 * (Real.log (2 + t)) ^ 2) * Real.log (2 * (Real.log (2 + t)) ^ 2)) ≤
              (16 * (Real.log t) ^ 2) * (64 * (Real.log t) ^ 4) :=
            mul_le_mul hA hB (mul_nonneg hll_nn hll_nn) (by positivity)
          have hABC : ((2 * (2 * (Real.log (2 + t)) ^ 2)) *
              (Real.log (2 * (Real.log (2 + t)) ^ 2) * Real.log (2 * (Real.log (2 + t)) ^ 2))) *
              Real.log (5 * t ^ 2) ≤
              ((16 * (Real.log t) ^ 2) * (64 * (Real.log t) ^ 4)) * (4 * Real.log t) :=
            mul_le_mul hAB h5_le h5_nn (by positivity)
          have hpow79 : (Real.log t) ^ 7 ≤ (Real.log t) ^ 9 := by
            have : (Real.log t) ^ 7 * 1 ≤ (Real.log t) ^ 7 * (Real.log t) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hlt0.le 7)
            nlinarith [this]
          calc _ = ((2 * (2 * (Real.log (2 + t)) ^ 2)) *
                  (Real.log (2 * (Real.log (2 + t)) ^ 2) * Real.log (2 * (Real.log (2 + t)) ^ 2))) *
                  Real.log (5 * t ^ 2) := by ring
            _ ≤ ((16 * (Real.log t) ^ 2) * (64 * (Real.log t) ^ 4)) * (4 * Real.log t) := hABC
            _ = 4096 * (Real.log t) ^ 7 := by ring
            _ ≤ 5000 * (Real.log t) ^ 9 := by nlinarith [pow_pos hlt0 7]
        have hden_pos : 0 < (Real.log 2) ^ 2 * t * Real.log t := by positivity
        have hlhs : 2 * (2 * (Real.log (2 + t)) ^ 2) * (Real.log (2 * (Real.log (2 + t)) ^ 2) / Real.log 2) *
            (Real.log (5 * t ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + t)) ^ 2) / t / Real.log t =
            (2 * (2 * (Real.log (2 + t)) ^ 2) * (Real.log (2 * (Real.log (2 + t)) ^ 2)) *
              (Real.log (5 * t ^ 2)) * Real.log (2 * (Real.log (2 + t)) ^ 2)) /
            ((Real.log 2) ^ 2 * t * Real.log t) := by ring
        have hrhs : (5000 / (Real.log 2) ^ 2) * ((Real.log t) ^ 8 / t) =
            (5000 * (Real.log t) ^ 9) / ((Real.log 2) ^ 2 * t * Real.log t) := by
          have hlt0 : Real.log t ≠ 0 := (show 0 < Real.log t by linarith).ne'
          field_simp [hlog2_pos.ne', hlt0]
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right hnum hden_pos.le
    have h4 : Tendsto (fun t : ℝ => (fixedIntegral * CM + 2 * (E₁ : ℝ)) / Real.log t) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogt
    have h5 : Tendsto (fun t : ℝ => 32 * Cpois * (Real.log (2 + t)) ^ 8 / (Real.log t) ^ 15 / Real.log t) atTop (nhds 0) := by
      have h0 : Tendsto (fun t : ℝ => (32 * Cpois) * ((Real.log (2 + t) / Real.log t) ^ 8 * (1 / (Real.log t) ^ 8))) atTop (nhds 0) := by
        have ha := hratio2t.pow 8
        have hb : Tendsto (fun t : ℝ => (1 : ℝ) / (Real.log t) ^ 8) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 8 ≠ 0)).comp hlogt)
        simpa using (ha.mul hb).const_mul (32 * Cpois)
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
      field_simp [hlt0]
    have h6 : Tendsto (fun t : ℝ =>
        4 * (Real.log (2 + t)) ^ 2 * (Real.log (5 * t ^ 2) / Real.log 2) / (Real.log t) ^ 4 / Real.log t) atTop (nhds 0) := by
      have hbound : Tendsto (fun t : ℝ => (64 / Real.log 2) / (Real.log t) ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlogt)
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have h5 : 0 < Real.log (5 * t ^ 2) := Real.log_pos (by nlinarith)
        positivity
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have h2t_le : Real.log (2 + t) ≤ 2 * Real.log t := by
          have : 2 + t ≤ t ^ 2 := by nlinarith
          have := Real.log_le_log (by linarith) this
          rw [Real.log_pow] at this; push_cast at this; linarith
        have h5_le : Real.log (5 * t ^ 2) ≤ 4 * Real.log t := by
          have h5t2 : 5 * t ^ 2 ≤ t ^ 4 := by
            have h2 : 5 ≤ t ^ 2 := by nlinarith
            nlinarith [sq_nonneg t]
          have := Real.log_le_log (by positivity) h5t2
          rw [Real.log_pow] at this; push_cast at this; linarith
        have h2t_nn : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
        have hnum : 4 * (Real.log (2 + t)) ^ 2 * Real.log (5 * t ^ 2) ≤ 64 * (Real.log t) ^ 3 := by
          have hsq : (Real.log (2 + t)) ^ 2 ≤ 4 * (Real.log t) ^ 2 := by nlinarith
          nlinarith [Real.log_nonneg (show 1 ≤ 5 * t ^ 2 by nlinarith)]
        have hden : 0 < Real.log 2 * (Real.log t) ^ 5 := by positivity
        have hlhs : 4 * (Real.log (2 + t)) ^ 2 * (Real.log (5 * t ^ 2) / Real.log 2) / (Real.log t) ^ 4 / Real.log t =
            (4 * (Real.log (2 + t)) ^ 2 * Real.log (5 * t ^ 2)) / (Real.log 2 * (Real.log t) ^ 5) := by ring
        have hrhs : (64 / Real.log 2) / (Real.log t) ^ 2 =
            (64 * (Real.log t) ^ 3) / (Real.log 2 * (Real.log t) ^ 5) := by
          field_simp [hlog2_pos.ne', hlt.ne']
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right hnum hden.le
    have h7 : Tendsto (fun t : ℝ =>
        120 * (Real.log t) ^ 11 * (Real.log (2 + t)) ^ 2 / t / Real.log t) atTop (nhds 0) := by
      have hbound : Tendsto (fun t : ℝ => 480 * ((Real.log t) ^ 12 / t)) atTop (nhds 0) := by
        simpa using (hpow_div 12).const_mul 480
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        positivity
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have h2t_le : Real.log (2 + t) ≤ 2 * Real.log t := by
          have : 2 + t ≤ t ^ 2 := by nlinarith
          have := Real.log_le_log (by linarith) this
          rw [Real.log_pow] at this; push_cast at this; linarith
        have h2t_nn : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
        have hsq : (Real.log (2 + t)) ^ 2 ≤ 4 * (Real.log t) ^ 2 := by nlinarith
        have hnum : 120 * (Real.log t) ^ 11 * (Real.log (2 + t)) ^ 2 ≤ 480 * (Real.log t) ^ 13 := by
          nlinarith [pow_pos hlt 11]
        have hlhs : 120 * (Real.log t) ^ 11 * (Real.log (2 + t)) ^ 2 / t / Real.log t =
            (120 * (Real.log t) ^ 11 * (Real.log (2 + t)) ^ 2) / (t * Real.log t) := by ring
        have hrhs : 480 * ((Real.log t) ^ 12 / t) =
            (480 * (Real.log t) ^ 13) / (t * Real.log t) := by
          field_simp [hlt.ne']
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right hnum (by positivity)
    have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
    simp only [add_zero] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall fun t => by ring)
  have hsmall_err := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hlim_err.eventually_lt_const (show (0 : ℝ) < fixedIntegral / 1000000 by
      have := fixedIntegral_pos; positivity))
  have hB_big : ∀ᶠ x : ℕ in atTop,
      1 ≤ ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 5⌋₊ ∧
      1 ≤ ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ ∧
      2 * (Real.log (2 + (x : ℝ))) ^ 2 < (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := by
    have h1 : Tendsto (fun t : ℝ => t / (Real.log t) ^ 5) atTop atTop := by
      have h5t : Tendsto (fun t : ℝ => (Real.log t) ^ 5 / t) atTop (nhds 0) := by
        simpa [Real.rpow_natCast, Real.rpow_one] using
          (isLittleO_log_rpow_rpow_atTop (5 : ℝ) zero_lt_one).tendsto_div_nhds_zero
      have h0 : Tendsto (fun t : ℝ => ((Real.log t) ^ 5 / t)⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h5t
          (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
              exact div_pos (pow_pos (Real.log_pos ht) 5) (by linarith))
      refine h0.congr' (Filter.Eventually.of_forall fun t => by rw [inv_div])
    have h2 : Tendsto (fun t : ℝ => (2 * (Real.log (2 + t)) ^ 2) * (Real.log t) ^ 4 / t) atTop (nhds 0) := by
      have hbound : Tendsto (fun t : ℝ => 8 * ((Real.log t) ^ 6 / t)) atTop (nhds 0) := by
        simpa [Real.rpow_natCast, Real.rpow_one] using
          ((isLittleO_log_rpow_rpow_atTop (6 : ℝ) zero_lt_one).tendsto_div_nhds_zero).const_mul 8
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have := Real.log_pos (show 1 < t by linarith); positivity
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with t ht
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have h2t_le : Real.log (2 + t) ≤ 2 * Real.log t := by
          have : 2 + t ≤ t ^ 2 := by nlinarith
          have := Real.log_le_log (by linarith) this
          rw [Real.log_pow] at this; push_cast at this; linarith
        have h2t_nn : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
        have hsq : (Real.log (2 + t)) ^ 2 ≤ 4 * (Real.log t) ^ 2 := by nlinarith
        have hnum : (2 * (Real.log (2 + t)) ^ 2) * (Real.log t) ^ 4 ≤ 8 * (Real.log t) ^ 6 := by
          nlinarith [pow_pos hlt 4]
        calc _ ≤ 8 * (Real.log t) ^ 6 / t := div_le_div_of_nonneg_right hnum (by linarith)
          _ = 8 * ((Real.log t) ^ 6 / t) := by ring
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h1.eventually_ge_atTop (2 : ℝ)),
                    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h2.eventually_lt_const zero_lt_one),
                    eventually_ge_atTop (20 : ℕ)] with x h1x h2x hx20
    have hlog1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
      have : Real.exp 1 ≤ (x : ℝ) := by
        have hxR : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < x by omega))).mpr this
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    refine ⟨Nat.le_floor (by linarith), Nat.le_floor ?_, ?_⟩
    · have hle : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg x) (pow_pos hlog_pos 4)
        have : (Real.log (x : ℝ)) ^ 4 * 1 ≤ (Real.log (x : ℝ)) ^ 4 * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlog_pos.le 4)
        simpa [pow_succ] using this
      linarith
    · rw [lt_div_iff₀ (pow_pos hlog_pos 4)]
      exact (div_lt_one (by exact_mod_cast (show 0 < x by omega))).mp h2x
  filter_upwards [eventually_ge_atTop (20 : ℕ), class_scaled_sum_near_main, hsmall_err, hB_big]
    with x hx20 hnear herr hBbig
  intro d r hd hdlog hr hroot q₀ r₀ W hstrip
  have hq₀ : 0 < q₀ := classMod_pos hd
  have hr₀ : r₀ < q₀ := classRoot_lt hr
  have hqroot : q₀ ∣ r₀ ^ 2 + 1 := classMod_dvd_classRoot_sq_add_one hroot
  have hq2 : 2 ∣ q₀ := dvd_mul_right 2 (d ^ 2)
  have hr2 : Odd r₀ := classRoot_odd (odd_of_sq_dvd_sq_add_one hroot)
  have hq4 : ¬ 4 ∣ q₀ := by
    have hodd : Odd d := odd_of_sq_dvd_sq_add_one hroot
    obtain ⟨t, ht⟩ := hodd
    rintro ⟨k, hk⟩
    have : q₀ = 2 * (2 * t + 1) ^ 2 := by dsimp [q₀, classMod]; rw [ht]
    have : 2 * (2 * t + 1) ^ 2 = 4 * (2 * t ^ 2 + 2 * t) + 2 := by ring
    omega
  have hxpos : 0 < x := by omega
  have hxRpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  have hlogx_gt1 : (1 : ℝ) < Real.log (x : ℝ) := by
    have hxR : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
    have : Real.exp 1 < (x : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt hxRpos).mpr this
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hq₀_le : (q₀ : ℝ) ≤ 2 * (Real.log (2 + (x : ℝ))) ^ 2 := by
    have hsq : (d : ℝ) ^ 2 ≤ (Real.log (2 + (x : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hdlog 2
    have hcast : (q₀ : ℝ) = 2 * (d : ℝ) ^ 2 := by dsimp [q₀, classMod]; push_cast; ring
    linarith
  have hq₀_ge2 : (2 : ℝ) ≤ (q₀ : ℝ) := by
    have : 2 ≤ q₀ := by dsimp [q₀, classMod]; nlinarith
    exact_mod_cast this
  have hWnn (n : ℕ) : 0 ≤ W n := by
    dsimp only [W]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg q₀) (fixedWindow_re_mem_unit _).1
    · exact le_rfl
  let y := ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊
  let B := ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 5⌋₊
  have hy1 : 1 ≤ y := hBbig.2.1
  have hB1 : 1 ≤ B := hBbig.1
  have hy_le_x : y ≤ x := by
    have h1 : (y : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 4 ≤ (x : ℝ) :=
      div_le_self hxRpos.le (one_le_pow₀ hlogx_gt1.le)
    exact_mod_cast h1.trans h2
  have hB_le_x : B ≤ x := by
    have h1 : (B : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ≤ (x : ℝ) :=
      div_le_self hxRpos.le (one_le_pow₀ hlogx_gt1.le)
    exact_mod_cast h1.trans h2
  have hsumW_eq : ∑ n ∈ Finset.Ioc x (2 * x), W n =
      (q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) 1).re :=
    (classSmoothedCount_one_eq_sum_W hr₀ hqroot hxpos).symm
  have hnear' := hnear d r hd hdlog hr hroot
  rw [← hsumW_eq] at hnear'
  have hsumW_lo : fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000 ≤ ∑ n ∈ Finset.Ioc x (2 * x), W n := by
    linarith [(abs_sub_le_iff.mp hnear').2]
  have hsumW_hi : ∑ n ∈ Finset.Ioc x (2 * x), W n ≤ 3 * (x : ℝ) := by
    have hI := fixedIntegral_bounds.2
    nlinarith [(abs_sub_le_iff.mp hnear').1, hxRpos]
  -- 1. Total log(n^2+1) lower bound
  have htotal_lo : 2 * (fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000) * Real.log (x : ℝ) ≤
      ∑ n ∈ Finset.Ioc x (2 * x), W n * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
    calc 2 * (fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000) * Real.log (x : ℝ)
        ≤ (∑ n ∈ Finset.Ioc x (2 * x), W n) * (2 * Real.log (x : ℝ)) := by nlinarith
      _ = ∑ n ∈ Finset.Ioc x (2 * x), W n * (2 * Real.log (x : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), W n * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          apply mul_le_mul_of_nonneg_left _ (hWnn n)
          have hxn : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
          have hsq : (x : ℝ) ^ 2 ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by push_cast; nlinarith
          have h1 := Real.log_le_log (pow_pos hxRpos 2) hsq
          rw [Real.log_pow] at h1; simpa using h1
  -- 2. Exact decomposition of log(n^2+1) at each n
  have hdecomp_n (n : ℕ) :
      Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ q₀),
          ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y),
          Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x),
          Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True),
          Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    have hfac := Real.log_nat_eq_sum_factorization (n ^ 2 + 1)
    simp only [Finsupp.sum, Nat.support_factorization] at hfac
    rw [hfac]
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (s := (n ^ 2 + 1).primeFactors)
      (p := fun p => p ∣ q₀) (f := fun p => ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ))).symm
    rw [hsplit1]
    have hlin_exc :
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀),
          ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) =
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hpf := (Finset.mem_filter.mp hp).1
      have h1 : 1 ≤ (n ^ 2 + 1).factorization p := factorization_pos_of_mem hpf
      rw [Nat.cast_sub h1]; ring
    rw [hlin_exc]
    have hlin_split :
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀), Real.log (p : ℝ)) ≤
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True), Real.log (p : ℝ)) := by
      have hs1 := (Finset.sum_filter_add_sum_filter_not
        (s := (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀))
        (p := fun p => p ≤ y) (f := fun p => Real.log (p : ℝ))).symm
      rw [hs1, Finset.filter_filter]
      have hs2 := (Finset.sum_filter_add_sum_filter_not
        (s := ((n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀)).filter (fun p => ¬ p ≤ y))
        (p := fun p => p ≤ x) (f := fun p => Real.log (p : ℝ))).symm
      rw [hs2]
      have hmid_eq : (((n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀)).filter (fun p => ¬ p ≤ y)).filter
          (fun p => p ≤ x) = (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x) := by
        ext p; simp only [Finset.mem_filter, not_le]; tauto
      have hhi_sub : (((n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀)).filter (fun p => ¬ p ≤ y)).filter
          (fun p => ¬ p ≤ x) ⊆ (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => x < p ∧ True) := by
        intro p hp; simp only [Finset.mem_filter, not_le] at hp ⊢; exact ⟨hp.1.1.1, hp.2, trivial⟩
      rw [hmid_eq, add_assoc]
      refine add_le_add le_rfl (add_le_add le_rfl ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg hhi_sub fun p _ _ => Real.log_natCast_nonneg p
    have hexc_split :
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      have hs := (Finset.sum_filter_add_sum_filter_not
        (s := (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀))
        (p := fun p => p ≤ B)
        (f := fun p => (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ))).symm
      rw [hs, Finset.filter_filter]
      refine add_le_add le_rfl ?_
      have hsub : ((n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀)).filter (fun p => ¬ p ≤ B) ⊆
          (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => B < p) := by
        intro p hp; simp only [Finset.mem_filter, not_le] at hp ⊢; exact ⟨hp.1.1, hp.2⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    linarith
  -- 3. Sum decomposition over n ∈ Ioc x (2x)
  have hsum_decomp :
      (∑ n ∈ Finset.Ioc x (2 * x), W n * Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) ≤
        (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ q₀),
          ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y),
          Real.log (p : ℝ)) +
        (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x),
          Real.log (p : ℝ)) +
        primeMass x W (fun _ => True) +
        (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    have hsum1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.Ioc x (2 * x)) =>
      mul_le_mul_of_nonneg_left (hdecomp_n n) (hWnn n)
    simp only [mul_add, Finset.sum_add_distrib] at hsum1
    have hpm : primeMass x W (fun _ => True) =
        ∑ n ∈ Finset.Ioc x (2 * x), W n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True),
            Real.log (p : ℝ) := by
      unfold primeMass
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp
    rw [hpm]
    exact hsum1
  -- 4. Bound (B): small primes p ≤ y, ¬ p ∣ q₀ via Poisson summation + Mertens
  have hB_bound :
      (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y),
        Real.log (p : ℝ)) ≤
      fixedIntegral * (x : ℝ) * (Real.log (x : ℝ) + CM) +
        32 * Cpois * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 15 := by
    let Sy := y.primesLE.filter (fun p => ¬ p ∣ q₀)
    have hswap :
        (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y),
          Real.log (p : ℝ)) =
        ∑ p ∈ Sy, ((q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re) * Real.log (p : ℝ) := by
      have hrow (n : ℕ) :
          W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y), Real.log (p : ℝ) =
            ∑ p ∈ Sy, (if p ∣ n ^ 2 + 1 then W n else 0) * Real.log (p : ℝ) := by
        have hEq : (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ y) =
            Sy.filter (fun p => p ∣ n ^ 2 + 1) := by
          ext p
          simp only [Sy, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨hp, hpd, _⟩, hnd, hle⟩; exact ⟨⟨⟨hle, hp⟩, hnd⟩, hpd⟩
          · rintro ⟨⟨⟨hle, hp⟩, hnd⟩, hpd⟩; exact ⟨⟨hp, hpd, by positivity⟩, hnd, hle⟩
        rw [hEq, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _; split_ifs <;> ring
      calc _ = ∑ n ∈ Finset.Ioc x (2 * x), ∑ p ∈ Sy, (if p ∣ n ^ 2 + 1 then W n else 0) * Real.log (p : ℝ) :=
            Finset.sum_congr rfl fun n _ => hrow n
        _ = ∑ p ∈ Sy, (∑ n ∈ Finset.Ioc x (2 * x), if p ∣ n ^ 2 + 1 then W n else 0) * Real.log (p : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
        _ = _ := by
            apply Finset.sum_congr rfl
            intro p hp
            obtain ⟨hp1, hnd⟩ := Finset.mem_filter.mp hp
            have hpPrime := (Nat.mem_primesLE.mp hp1).2
            have hcop : p.Coprime q₀ := hpPrime.coprime_iff_not_dvd.mpr hnd
            rw [classSmoothedCount_prime_eq_sum_W hr₀ hqroot hxpos hcop]
    rw [hswap]
    have hterm (p : ℕ) (hp : p ∈ Sy) :
        ((q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re) * Real.log (p : ℝ) ≤
          fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
          2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 * Real.log (x : ℝ) := by
      obtain ⟨hp1, hnd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hple, hpPrime⟩ := Nat.mem_primesLE.mp hp1
      have hcop : p.Coprime q₀ := hpPrime.coprime_iff_not_dvd.mpr hnd
      have hdisc := classSmoothedDiscrepancy_short_le hq₀ hpPrime.pos hr₀ fixedWindow 2 hxRpos
      rw [branchRoots_card_eq_rho_of_coprime hq₀ hpPrime.pos hr₀ hqroot hcop] at hdisc
      have hre := hybridClassError_eq_discrepancy_re_of_coprime hq₀ hpPrime.pos hr₀ hqroot
        hcop fixedWindow fixedWindow_im (x : ℝ)
      have habs : |(classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re -
          fixedIntegral * (x : ℝ) / (q₀ : ℝ) * (rho p : ℝ) / (p : ℝ)| ≤
          Cpois * (rho p : ℝ) * ((q₀ : ℝ) * (p : ℝ) / (x : ℝ)) ^ 3 := by
        have h1 : (classSmoothedDiscrepancy q₀ r₀ fixedWindow (x : ℝ) p).re =
            (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re -
              fixedIntegral * (x : ℝ) / (q₀ : ℝ) * (rho p : ℝ) / (p : ℝ) := by
          rw [← hre]
          unfold hybridClassError hybridClassCount classMainScale fixedIntegral
          rw [ite_eq_left hcop]
        rw [← h1]
        have hdisc' : ‖classSmoothedDiscrepancy q₀ r₀ fixedWindow (x : ℝ) p‖ ≤
            Cpois * (rho p : ℝ) * ((q₀ : ℝ) * (p : ℝ) / (x : ℝ)) ^ 3 := by
          simpa [Cpois, Nat.cast_mul] using hdisc
        exact (Complex.abs_re_le_norm _).trans hdisc'
      have hq0pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
      have hmul : (q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re ≤
          fixedIntegral * (x : ℝ) * (rho p : ℝ) / (p : ℝ) +
          Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 * (p : ℝ) ^ 3 / (x : ℝ) ^ 3 := by
        have hup := (abs_sub_le_iff.mp habs).1
        have h1 := mul_le_mul_of_nonneg_left hup hq0pos.le
        have hlhs : (q₀ : ℝ) * ((classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re -
            fixedIntegral * (x : ℝ) / (q₀ : ℝ) * (rho p : ℝ) / (p : ℝ)) =
            (q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re -
            fixedIntegral * (x : ℝ) * (rho p : ℝ) / (p : ℝ) := by
          field_simp [hq0pos.ne']
        have hrhs : (q₀ : ℝ) * (Cpois * (rho p : ℝ) * ((q₀ : ℝ) * (p : ℝ) / (x : ℝ)) ^ 3) =
            Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 * (p : ℝ) ^ 3 / (x : ℝ) ^ 3 := by
          rw [div_pow, mul_pow]; ring
        rw [hlhs, hrhs] at h1
        linarith
      have hrho2 : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hpPrime
      have hp_le_yR : (p : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 :=
        (by exact_mod_cast hple : (p : ℝ) ≤ (y : ℝ)).trans (Nat.floor_le (by positivity))
      have hp_le_xR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hple.trans hy_le_x
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpPrime.pos) hp_le_xR
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      calc _ ≤ (fixedIntegral * (x : ℝ) * (rho p : ℝ) / (p : ℝ) +
                Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 * (p : ℝ) ^ 3 / (x : ℝ) ^ 3) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hmul hlogp_nn
        _ = fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
            Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 * (p : ℝ) ^ 3 / (x : ℝ) ^ 3 * Real.log (p : ℝ) := by ring
        _ ≤ fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
            2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 * Real.log (x : ℝ) := by
            refine add_le_add le_rfl ?_
            have hp3 : (p : ℝ) ^ 3 ≤ ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_yR 3
            have hstep : Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 * (p : ℝ) ^ 3 ≤
                2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 := by
              have h1 : Cpois * (rho p : ℝ) ≤ 2 * Cpois := by nlinarith
              have h2 : Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 ≤ 2 * Cpois * (q₀ : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
              calc _ ≤ (2 * Cpois * (q₀ : ℝ) ^ 4) * (p : ℝ) ^ 3 :=
                    mul_le_mul_of_nonneg_right h2 (by positivity)
                _ ≤ _ := mul_le_mul_of_nonneg_left hp3 (by positivity)
            have hdiv : Cpois * (rho p : ℝ) * (q₀ : ℝ) ^ 4 * (p : ℝ) ^ 3 / (x : ℝ) ^ 3 ≤
                2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 :=
              div_le_div_of_nonneg_right hstep (by positivity)
            exact mul_le_mul hdiv hlogp_le hlogp_nn (by positivity)
    calc _ ≤ ∑ p ∈ Sy,
              (fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
                2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 * Real.log (x : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = fixedIntegral * (x : ℝ) * (∑ p ∈ Sy, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
          (Sy.card : ℝ) * (2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 * Real.log (x : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ fixedIntegral * (x : ℝ) * (Real.log (x : ℝ) + CM) +
          32 * Cpois * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 15 := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (mul_nonneg fixedIntegral_pos.le hxRpos.le)
            calc ∑ p ∈ Sy, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)
                ≤ ∑ p ∈ y.primesLE, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun p _ _ => by have := Real.log_natCast_nonneg p; positivity)
              _ ≤ Real.log (y : ℝ) + CM := hMertens y hy1
              _ ≤ Real.log (x : ℝ) + CM := by
                  gcongr
          · have hSycard : (Sy.card : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := by
              have h1 : Sy.card ≤ y.primesLE.card := Finset.card_filter_le _ _
              have h2 : y.primesLE.card ≤ y := by
                rw [Nat.primesLE_eq_filter_Ioc_zero]
                exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Ioc, Nat.sub_zero])
              exact (by exact_mod_cast h1.trans h2 : (Sy.card : ℝ) ≤ (y : ℝ)).trans
                (Nat.floor_le (by positivity))
            have hq4_le : (q₀ : ℝ) ^ 4 ≤ 16 * (Real.log (2 + (x : ℝ))) ^ 8 := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg q₀) hq₀_le 4
              calc (q₀ : ℝ) ^ 4 ≤ (2 * (Real.log (2 + (x : ℝ))) ^ 2) ^ 4 := h1
                _ = 16 * (Real.log (2 + (x : ℝ))) ^ 8 := by ring
            have hcoef : 2 * Cpois * (q₀ : ℝ) ^ 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 * Real.log (x : ℝ) ≤
                32 * Cpois * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 11 := by
              have hsimp : ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) ^ 3 / (x : ℝ) ^ 3 * Real.log (x : ℝ) =
                  1 / (Real.log (x : ℝ)) ^ 11 := by
                field_simp [hxRpos.ne', hlogx_pos.ne']
              calc _ = 2 * Cpois * (q₀ : ℝ) ^ 4 * (1 / (Real.log (x : ℝ)) ^ 11) := by
                    rw [← hsimp]; ring
                _ ≤ 2 * Cpois * (16 * (Real.log (2 + (x : ℝ))) ^ 8) * (1 / (Real.log (x : ℝ)) ^ 11) := by
                    gcongr
                _ = _ := by ring
            calc _ ≤ ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) *
                      (32 * Cpois * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 11) :=
                  mul_le_mul hSycard hcoef (by positivity) (by positivity)
              _ = 32 * Cpois * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 15 := by
                  ring
  -- 5. Bound (C): strip (y, x] matches hypothesis hstrip
  have hC_bound :
      (∑ n ∈ Finset.Ioc x (2 * x),
        W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x),
          Real.log (p : ℝ)) ≤
      (1 / 1000000) * fixedIntegral * (x : ℝ) * Real.log (x : ℝ) := by
    let Sstrip := (Finset.Ioc y x).filter Nat.Prime
    have hswap :
        (∑ n ∈ Finset.Ioc x (2 * x),
          W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x),
            Real.log (p : ℝ)) ≤
        ∑ p ∈ Sstrip, ((q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re) * Real.log (p : ℝ) := by
      have hrow (n : ℕ) :
          W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x), Real.log (p : ℝ) ≤
            ∑ p ∈ Sstrip, (if p ∣ n ^ 2 + 1 then W n else 0) * Real.log (p : ℝ) := by
        have hsub : (n ^ 2 + 1).primeFactors.filter (fun p : ℕ => ¬ p ∣ q₀ ∧ y < p ∧ p ≤ x) ⊆
            Sstrip.filter (fun p => p ∣ n ^ 2 + 1) := by
          intro p hp
          obtain ⟨hpf, _, hpy, hpx⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpPrime, hpd, _⟩ := Nat.mem_primeFactors.mp hpf
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpy, hpx⟩, hpPrime⟩, hpd⟩
        calc _ ≤ W n * ∑ p ∈ Sstrip.filter (fun p => p ∣ n ^ 2 + 1), Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p) (hWnn n)
          _ = _ := by
              rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
      calc _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), ∑ p ∈ Sstrip, (if p ∣ n ^ 2 + 1 then W n else 0) * Real.log (p : ℝ) :=
            Finset.sum_le_sum fun n _ => hrow n
        _ = ∑ p ∈ Sstrip, (∑ n ∈ Finset.Ioc x (2 * x), if p ∣ n ^ 2 + 1 then W n else 0) * Real.log (p : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
        _ = _ := by
            apply Finset.sum_congr rfl
            intro p hp
            obtain ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
            have hpy : y < p := (Finset.mem_Ioc.mp hpI).1
            have hqp : q₀ < p := by
              have h1 : (q₀ : ℝ) < (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := hq₀_le.trans_lt hBbig.2.2
              have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 4 < (y : ℝ) + 1 := Nat.lt_floor_add_one _
              have h3 : (y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpy
              exact_mod_cast h1.trans (h2.trans_le h3)
            have hcop : p.Coprime q₀ :=
              hpPrime.coprime_iff_not_dvd.mpr fun hd => (Nat.le_of_dvd hq₀ hd).not_gt hqp
            rw [classSmoothedCount_prime_eq_sum_W hr₀ hqroot hxpos hcop]
    exact hswap.trans hstrip
  -- 6. Bound (A), (D1), (D2) in terms of the asymptotic envelope in herr
  have hA_raw := class_div_q0_mass_upper hq₀ hr₀ hq2 hr2 hq4 hqroot (by omega : 1 ≤ x)
  have hD1_raw := class_small_prime_pow_excess_upper hq₀ hr₀ hq2 (by omega : 1 ≤ x) (B := B)
  have hD2_raw := class_large_prime_pow_excess_upper (q₀ := q₀) (r₀ := r₀) (B := B) (by omega : 5 ≤ x)
  have hlogq_le : Real.log (q₀ : ℝ) ≤ Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) :=
    Real.log_le_log (by exact_mod_cast hq₀) hq₀_le
  have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_natCast_nonneg q₀
  have hpf_le : (q₀.primeFactors.card : ℝ) ≤ Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2 :=
    (primeFactors_card_le_log2 hq₀).trans (div_le_div_of_nonneg_right hlogq_le (Real.log_pos (by norm_num)).le)
  have hK_le : ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) ≤ Real.log (5 * (x : ℝ) ^ 2) / Real.log 2 := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 (4 * x ^ 2 + 1) ≤ 5 * (x : ℝ) ^ 2 := by
      have h1 : 2 ^ Nat.log 2 (4 * x ^ 2 + 1) ≤ 4 * x ^ 2 + 1 := Nat.pow_log_le_self 2 (by positivity)
      have h2 : ((2 ^ Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) ≤ ((4 * x ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      push_cast at h2; nlinarith
    have hlog := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  have hA_bound :
      (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ q₀),
        ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      3 * (x : ℝ) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) +
      4 * (x : ℝ) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) +
      2 * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) *
        (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) := by
    refine hA_raw.trans ?_
    have h1 : (∑ n ∈ Finset.Ioc x (2 * x), W n) * Real.log (q₀ : ℝ) ≤
        3 * (x : ℝ) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) :=
      mul_le_mul hsumW_hi hlogq_le hlogq_nn (by positivity)
    have h2 : 2 * (x : ℝ) * (q₀.primeFactors.card : ℝ) ≤
        4 * (x : ℝ) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) := by
      have := mul_le_mul_of_nonneg_left hpf_le (show (0 : ℝ) ≤ 2 * (x : ℝ) by positivity)
      have hnn : 0 ≤ Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2 :=
        (Nat.cast_nonneg _).trans hpf_le
      nlinarith
    have hx20R : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
    have hlog5_nn : 0 ≤ Real.log (5 * (x : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2x_nn : 0 ≤ Real.log (2 + (x : ℝ)) := Real.log_nonneg (by linarith)
    have hlogq2_nn : 0 ≤ Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) := hlogq_nn.trans hlogq_le
    have h3 : 2 * (q₀ : ℝ) * (q₀.primeFactors.card : ℝ) * ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) * Real.log (q₀ : ℝ) ≤
        2 * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) *
          (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) := by
      gcongr
    linarith
  have hD1_bound :
      (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ q₀ ∧ p ≤ B),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      2 * (x : ℝ) * (E₁ : ℝ) +
      4 * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 2 * (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) /
        (Real.log (x : ℝ)) ^ 4 := by
    refine hD1_raw.trans ?_
    refine add_le_add le_rfl ?_
    have hB_leR : (B : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := Nat.floor_le (by positivity)
    have hlogB_le : Real.log (B : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hB1) (by exact_mod_cast hB_le_x)
    have hx20R : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
    have hlog5_nn : 0 ≤ Real.log (5 * (x : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc 2 * (q₀ : ℝ) * ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) * (B : ℝ) * Real.log (B : ℝ)
        ≤ 2 * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) *
            ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) * Real.log (x : ℝ) := by
          gcongr
      _ = 4 * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 2 * (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) /
            (Real.log (x : ℝ)) ^ 4 := by
          field_simp [hlogx_pos.ne']; ring
  have hD2_bound :
      (∑ n ∈ Finset.Ioc x (2 * x), W n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
        (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      120 * (Real.log (x : ℝ)) ^ 11 * (Real.log (2 + (x : ℝ))) ^ 2 := by
    refine hD2_raw.trans ?_
    have hM_le : (((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ) ≤ 5 * (Real.log (x : ℝ)) ^ 10 := by
      have hB1_gt : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 < ((B + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hdiv : (((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ) ≤
          ((4 * x ^ 2 + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (4 * x ^ 2 + 1) ((B + 1) ^ 2)
      have hnum : ((4 * x ^ 2 + 1 : ℕ) : ℝ) ≤ 5 * (x : ℝ) ^ 2 := by
        have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
        push_cast; nlinarith
      have hden : ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) ^ 2 ≤ ((B + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB1_gt.le 2
      calc _ ≤ (5 * (x : ℝ) ^ 2) / ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) ^ 2 :=
            hdiv.trans (div_le_div₀ (by positivity) hnum (by positivity) hden)
        _ = 5 * (Real.log (x : ℝ)) ^ 10 := by
            field_simp [hxRpos.ne', hlogx_pos.ne']
    calc 12 * ((((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ)) * (q₀ : ℝ) * Real.log (x : ℝ)
        ≤ 12 * (5 * (Real.log (x : ℝ)) ^ 10) * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * Real.log (x : ℝ) := by
          gcongr
      _ = 120 * (Real.log (x : ℝ)) ^ 11 * (Real.log (2 + (x : ℝ))) ^ 2 := by ring
  -- 7. Combine all bounds with herr!
  have herr_scaled :
      3 * (x : ℝ) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) +
      4 * (x : ℝ) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) +
      2 * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) *
        (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) +
      fixedIntegral * (x : ℝ) * CM +
      32 * Cpois * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 15 +
      2 * (x : ℝ) * (E₁ : ℝ) +
      4 * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 2 * (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) /
        (Real.log (x : ℝ)) ^ 4 +
      120 * (Real.log (x : ℝ)) ^ 11 * (Real.log (2 + (x : ℝ))) ^ 2 ≤
      (1 / 1000000) * fixedIntegral * (x : ℝ) * Real.log (x : ℝ) := by
    have h1 := (div_lt_iff₀ hlogx_pos).mp herr
    have h2 := mul_le_mul_of_nonneg_left h1.le hxRpos.le
    refine le_trans ?_ (h2.trans_eq (by ring))
    have hEq :
        (x : ℝ) * (3 * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) +
          4 * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) +
          2 * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) *
            (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / (x : ℝ) +
          fixedIntegral * CM +
          32 * Cpois * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 15 +
          2 * (E₁ : ℝ) +
          4 * (Real.log (2 + (x : ℝ))) ^ 2 * (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) / (Real.log (x : ℝ)) ^ 4 +
          120 * (Real.log (x : ℝ)) ^ 11 * (Real.log (2 + (x : ℝ))) ^ 2 / (x : ℝ)) =
        3 * (x : ℝ) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) +
        4 * (x : ℝ) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) +
        2 * (2 * (Real.log (2 + (x : ℝ))) ^ 2) * (Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) / Real.log 2) *
          (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) * Real.log (2 * (Real.log (2 + (x : ℝ))) ^ 2) +
        fixedIntegral * (x : ℝ) * CM +
        32 * Cpois * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 8 / (Real.log (x : ℝ)) ^ 15 +
        2 * (x : ℝ) * (E₁ : ℝ) +
        4 * (x : ℝ) * (Real.log (2 + (x : ℝ))) ^ 2 * (Real.log (5 * (x : ℝ) ^ 2) / Real.log 2) /
          (Real.log (x : ℝ)) ^ 4 +
        120 * (Real.log (x : ℝ)) ^ 11 * (Real.log (2 + (x : ℝ))) ^ 2 := by
      field_simp [hxRpos.ne']
    rw [hEq]
  have hI_lo : (1 / 2 : ℝ) ≤ fixedIntegral := fixedIntegral_bounds.1
  have hmain_gap : 2 * (fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000) * Real.log (x : ℝ) -
      fixedIntegral * (x : ℝ) * Real.log (x : ℝ) -
      2 * ((1 / 1000000) * fixedIntegral * (x : ℝ) * Real.log (x : ℝ)) ≥
      (1 - 1 / 100000) * fixedIntegral * (x : ℝ) * Real.log (x : ℝ) := by
    have hxl : 0 ≤ (x : ℝ) * Real.log (x : ℝ) := mul_nonneg hxRpos.le hlogx_pos.le
    nlinarith
  linarith [htotal_lo, hsum_decomp, hA_bound, hB_bound, hC_bound, hD1_bound, hD2_bound, herr_scaled, hmain_gap]

end Conjectures.QuadraticPrimes.RedAForcedClass
end

/-! === Part3_ClassSieve.lean === -/

section

open scoped BigOperators Classical SchwartzMap Topology ContDiff
open Filter Finset MeasureTheory Set
open MathlibNt.SieveTheory
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity

namespace Conjectures.QuadraticPrimes.RedAForcedSieve

structure AbsCountFamily where
  val : ℝ → ℕ → ℝ
  mass : ℝ
  nonneg : ∀ x n, 0 ≤ val x n
  vanish : ∀ x u p, p.Prime → p ∣ u → rootSievePrimeDensity p = 0 → val x u = 0

def absPrimeSum (w : AbsCountFamily) (x : ℕ) (keep : ℕ → Prop) : ℝ :=
  ∑ p ∈ LpfBaselineRootPhases.primeModuli x keep, w.val (x : ℝ) p * Real.log (p : ℝ)

theorem absPrimeSum_mono (w : AbsCountFamily) (x : ℕ) {p q : ℕ → Prop} (h : ∀ n, p n → q n) :
    absPrimeSum w x p ≤ absPrimeSum w x q := by
  classical
  unfold absPrimeSum LpfBaselineRootPhases.primeModuli
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => ?_)
  · intro k hk
    obtain ⟨hkI, hkP, hkp⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hkI, hkP, h k hkp⟩
  · exact mul_nonneg (w.nonneg (x : ℝ) k) (Real.log_natCast_nonneg k)

theorem absPrimeSum_partition (w : AbsCountFamily) (x : ℕ) (p q : ℕ → Prop) :
    absPrimeSum w x p = absPrimeSum w x (fun n => p n ∧ q n) + absPrimeSum w x (fun n => p n ∧ ¬ q n) := by
  classical
  have hEqSet : LpfBaselineRootPhases.primeModuli x p =
      LpfBaselineRootPhases.primeModuli x (fun n => p n ∧ q n) ∪
      LpfBaselineRootPhases.primeModuli x (fun n => p n ∧ ¬ q n) := by
    ext k
    simp only [Finset.mem_union, LpfBaselineRootPhases.primeModuli, Finset.mem_filter]
    tauto
  have hdisj : Disjoint
      (LpfBaselineRootPhases.primeModuli x (fun n => p n ∧ q n))
      (LpfBaselineRootPhases.primeModuli x (fun n => p n ∧ ¬ q n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [LpfBaselineRootPhases.primeModuli, Finset.mem_filter] at hk1 hk2
    exact hk2.2.2.2 hk1.2.2.2
  unfold absPrimeSum
  rw [hEqSet, Finset.sum_union hdisj]

def abs_observedTailPrimeWeight (w : AbsCountFamily) (x r P : ℝ) (n : ℕ) : ℝ :=
  LpfBaselineRootPhases.smoothModulusWeight r ((n : ℝ) / P) * Real.log (n : ℝ) * w.val x n

theorem abs_smoothed_count_real_nonneg (w : AbsCountFamily) (_hw : True)
    {x : ℕ} (_hx : 0 < x) (_hSupport : True) (p : ℕ) : 0 ≤ w.val (x : ℝ) p :=
  w.nonneg (x : ℝ) p

theorem abs_observed_tail_prime_weight_nonneg (w : AbsCountFamily) (_hw : True)
    {x : ℕ} (_hx : 0 < x) (_hSupport : True)
    {r : ℝ} (hr : 1 < r) (P : ℝ) (p : ℕ) : 0 ≤ abs_observedTailPrimeWeight w (x : ℝ) r P p := by
  have hψ := (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.1 ((p : ℝ) / P)
  have hLog : 0 ≤ Real.log (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hp)
  exact mul_nonneg (mul_nonneg hψ.1 hLog) (w.nonneg (x : ℝ) p)

theorem abs_observed_tail_prime_weight_zero_outside (w : AbsCountFamily) (x : ℝ)
    {P r : ℝ} (hP : 0 < P) (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) {p : ℕ}
    (hp : p ∉ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊) : abs_observedTailPrimeWeight w x r P p = 0 := by
  have hOutside : (p : ℝ) / P ∉ Set.Ioo 1 (r ^ 2) := by
    rintro ⟨hL, hU⟩
    have hLP : P < (p : ℝ) := by simpa only [one_mul] using (lt_div_iff₀ hP).mp hL
    have hUP : (p : ℝ) ≤ 2 * P := ((div_lt_iff₀ hP).mp hU).le.trans
      (mul_le_mul_of_nonneg_right hr₂ hP.le)
    exact hp (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hP.le).mpr hLP, Nat.le_floor hUP⟩)
  unfold abs_observedTailPrimeWeight
  rw [(LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ hOutside, zero_mul, zero_mul]


theorem abs_tail_window_real_sieve_difference (w : AbsCountFamily) (x r P Xb : ℝ) (hP : 0 < P)
    {n : ℕ} (hn : 0 < n) :
    abs_observedTailPrimeWeight w x r P n -
      Xb * (P⁻¹ * LpfBaselineRootPhases.modulusLogDensity r P ((n : ℝ) / P) * (rho n : ℝ)) =
    LpfBaselineRootPhases.smoothModulusWeight r ((n : ℝ) / P) * Real.log (n : ℝ) *
      (w.val x n - Xb * (rho n : ℝ) / n) := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hEq : P * ((n : ℝ) / P) = (n : ℝ) := by field_simp [hP.ne']
  unfold abs_observedTailPrimeWeight LpfBaselineRootPhases.modulusLogDensity
  rw [hEq]
  field_simp [hP.ne', hN] <;> ring


def abs_fsixWindowDiscrepancy (w : AbsCountFamily) (x r P Xb : ℝ) (n : ℕ) : ℝ :=
  fsixWindowWeight r P n * (w.val x n - Xb * (rho n : ℝ) / n)


theorem abs_fsix_window_discrepancy_support (w : AbsCountFamily) (x Xb : ℝ)
    {r P : ℝ} (hr : 1 < r) (hP : 0 < P) {n : ℕ}
    (hn : abs_fsixWindowDiscrepancy w x r P Xb n ≠ 0) :
    P < (n : ℝ) ∧ (n : ℝ) < r ^ 2 * P := by
  have hW : LpfBaselineRootPhases.smoothModulusWeight r ((n : ℝ) / P) ≠ 0 := by
    intro h
    apply hn
    simp only [abs_fsixWindowDiscrepancy, fsixWindowWeight, h, zero_mul]
  have h := not_not.mp fun hh => hW ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ hh)
  change 1 < (n : ℝ) / P ∧ (n : ℝ) / P < r ^ 2 at h
  exact ⟨by simpa only [one_mul] using (lt_div_iff₀ hP).mp h.1, (div_lt_iff₀ hP).mp h.2⟩


theorem abs_fsix_strict_model_subtraction (w : AbsCountFamily) {x α : ℝ} (hx : 1 < x)
    (r l u Xb : ℝ) :
    let P := x ^ α
    sixthObservedStrictWindow x α l u
      (fun n => fsixWindowWeight r P n * w.val x n) -
      Xb * sixthRootModelStrictWindow r x α l u =
    sixthObservedStrictWindow x α l u (abs_fsixWindowDiscrepancy w x r P Xb) := by
  intro P
  unfold sixthObservedStrictWindow sixthRootModelStrictWindow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  let y := x ^ (α - Real.log (p : ℝ) / Real.log x)
  have hY : 0 < y := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hP : (p : ℝ) * y = P := prime_rescaled_cofactor_product hx hp'
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hRatio : ((p * n : ℕ) : ℝ) / P = (n : ℝ) / y := by
    rw [Nat.cast_mul, ← hP]
    field_simp [hY.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast hp'.pos.ne')] <;> ring
  unfold abs_fsixWindowDiscrepancy fsixWindowWeight
  rw [hRatio, Nat.cast_mul]
  ring

set_option maxHeartbeats 1200000 in


theorem abs_f_six_actual_strict_window_typeII (w : AbsCountFamily) {x α r l u Xb C E : ℝ}
    (hx : 1 < x) (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hC : 0 ≤ C)
    (hX : (⌊2 * x ^ α⌋₊ : ℝ) ≤ x ^ C)
    (hpBound : ∀ p ∈ (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime,
       ((p + 1 : ℕ) : ℝ) ≤ x ^ C)
    (hType :
      let a := abs_fsixWindowDiscrepancy w x r (x ^ α) Xb
      let S := (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime
      let R := (squarefreeMobiusFactors ⌊2 * x ^ α⌋₊).image (fun s => s.1 * s.2)
      ∀ (c d : ℕ → ℂ), (∀ m ∈ R, ‖c m‖ ≤ (m.divisors.card : ℝ)) →
      (∀ p ∈ S, ‖d p‖ ≤ 1) → ‖∑ m ∈ R, ∑ p ∈ S, c m * d p * (a (p * m) : ℂ)‖ ≤ E) :
    let P := x ^ α
    |sixthObservedStrictWindow x α l u
        (fun n => fsixWindowWeight r P n * w.val x n) -
        Xb * sixthRootModelStrictWindow r x α l u| ≤
      (8 * ((C + 1) * Real.log x + Real.log 4) + 4) * (Real.exp C * E) := by
  intro P
  rw [abs_fsix_strict_model_subtraction w hx]
  let X := ⌊2 * P⌋₊
  let S := (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime
  let a := abs_fsixWindowDiscrepancy w x r P Xb
  have hP : 0 < P := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hOut : ∀ n > X, a n = 0 := by
    intro n hn
    by_contra h
    have hSupport := (abs_fsix_window_discrepancy_support w x Xb hr hP h).2
    have hN : (n : ℝ) ≤ 2 * P := hSupport.le.trans (mul_le_mul_of_nonneg_right hr₂ hP.le)
    exact hn.not_ge (Nat.le_floor hN)
  have hEq : sixthObservedStrictWindow x α l u a = ∑ p ∈ S, weightedRoughSum a X p (p + 1) := by
    unfold sixthObservedStrictWindow
    apply Finset.sum_congr rfl
    intro p hp
    exact strict_window_eq_rough_sum_of_support hx hr₂ (Finset.mem_filter.mp hp).2 a
      (fun _ h => abs_fsix_window_discrepancy_support w x Xb hr hP h)
  rw [hEq]
  exact f_six_rough_prime_branch_perron hx hC a X hX hOut S
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, hpBound p hp⟩) hType


def abs_realRootWindowError (w : AbsCountFamily) (x Xb : ℝ) (k : ℕ) : ℝ :=
  w.val x k - Xb * (rho k : ℝ) / k


def abs_SixthBranchTypeII (w : AbsCountFamily) (x Xb ν E : ℝ) : Prop :=
  ∀ M N : ℝ, 1 ≤ N → N ≤ M → 2 * x ≤ M * N →
    let α := Real.log (M * N) / Real.log x
    let β := Real.log N / Real.log x
    1 ≤ α → α - 1 + 2 * ν ≤ β → β ≤ (2 - α) / 3 - 4 * ν / 3 →
      ∀ S T : Finset ℕ, (∀ m ∈ S, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ T, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
        ∀ a b : ℕ → ℂ, (∀ m ∈ S, ‖a m‖ ≤ (m.divisors.card : ℝ)) →
         (∀ n ∈ T, ‖b n‖ ≤ 1) → (∀ n ∈ T, b n ≠ 0 → Squarefree n) →
         ‖∑ m ∈ S, ∑ n ∈ T, a m * b n * (abs_realRootWindowError w x Xb (m * n) : ℂ)‖ ≤ E


theorem abs_fsix_observed_weight_nonneg (w : AbsCountFamily) (_hw : True)
    {x r : ℝ} (_hx : 0 < x) (hr : 1 < r) (P : ℝ) (k : ℕ) :
    0 ≤ fsixWindowWeight r P k * w.val x k := by
  have hψ := (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.1 ((k : ℝ) / P)
  have hLog : 0 ≤ Real.log (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hk)
  exact mul_nonneg (mul_nonneg hψ.1 hLog) (w.nonneg x k)

def abs_smoothRootTypeIDiscrepancy (w : AbsCountFamily) (x r P Xb : ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 D, |∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun n => d ∣ n),
    fsixWindowWeight r P n * (w.val x n - Xb * (rho n : ℝ) / n)|


theorem abs_middle_observed_rough_window_sieve_bound {r ε η s : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hε : 0 < ε) (hη : 0 < η) (hs : 3 / 2 ≤ s) (hs' : s ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop,
      let D := ⌊(z : ℝ) ^ s⌋₊
      ∀ (w : AbsCountFamily) (hw : True)
        {x : ℝ} (hx : 0 < x) (P Xb E : ℝ), 1 ≤ P → (D : ℝ) ≤ P →
        0 ≤ Xb → abs_smoothRootTypeIDiscrepancy w x r P Xb D ≤ E →
        weightedRoughSum (abs_observedTailPrimeWeight w x r P) ⌊2 * P⌋₊ 1 z ≤
          Xb * (∫ t in (1 : ℝ)..r ^ 2,
            (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (P * t)) *
            (2 / s + ε) / Real.log (z : ℝ) + E +
          C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + η) := by
  obtain ⟨C₁, hC₁, hSieve⟩ := upper_dyadic_rough_window hε hη hs hs'
  obtain ⟨C₂, hC₂, hWeight⟩ := LpfBaselineRootPhases.modulus_log_density_sieve_weight hr hr₂
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, hSieve.mono fun z hZ => ?_⟩
  intro D w hw x hx P Xb E hP hL hXb hType
  obtain ⟨g, hψ₁, hψ₂, hψ₀, hG, hD, hGrad, hInt⟩ := hWeight P hP
  let ψ := LpfBaselineRootPhases.modulusLogDensity r P
  let B := C₂ * (1 + Real.log P)
  let O := abs_observedTailPrimeWeight w x r P
  let A (n : ℕ) := Xb * (P⁻¹ * ψ ((n : ℝ) / P) * (rho n : ℝ))
  let S := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  have hP₀ := zero_lt_one.trans_le hP
  have hO : ∀ n, 0 ≤ O n := abs_fsix_observed_weight_nonneg w hw hx hr P
  have hDifference : (∑ d ∈ Finset.Ioc 0 D, |∑ n ∈ S.filter (fun n => d ∣ n), (O n - A n)|) =
      abs_smoothRootTypeIDiscrepancy w x r P Xb D := by
    unfold abs_smoothRootTypeIDiscrepancy
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg abs
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    exact abs_tail_window_real_sieve_difference w x r P Xb hP₀ hn₀
  have hB : 0 ≤ B := mul_nonneg hC₂.le (by linarith only [Real.log_nonneg hP])
  have hMain := hZ P hL O ψ g B Xb hO hXb hB hψ₁ hψ₂ hψ₀ hG hD hGrad E (hDifference.trans_le hType)
  have hS : S ⊆ Finset.Ioc 0 ⌊2 * P⌋₊ := fun n hn => by
    have h := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h.1, h.2⟩
  have hRough := weighted_rough_le_quadratic_sifted_sum O hO ⌊2 * P⌋₊ z S
    (Xb * (rootModelConstant * (∫ t in (1 : ℝ)..2, ψ t))) hS
    (fun n _ h => abs_observed_tail_prime_weight_zero_outside w x hP₀ hr hr₂ h)
  have h := hRough.trans hMain
  rw [show (∫ t in (1 : ℝ)..2, ψ t) = ∫ t in (1 : ℝ)..r ^ 2, ψ t from hInt] at h
  refine h.trans_eq ?_
  unfold B ψ LpfBaselineRootPhases.modulusLogDensity
  ring


theorem abs_early_observed_model_discrepancy (w : AbsCountFamily) (x r : ℝ) {P Xb : ℝ}
    (hP : 0 < P) (hXb : 0 < Xb) {k : ℕ} :
    abs_observedTailPrimeWeight w x r P k / Xb - logarithmicRootModelWeight P (earlyModulusDensity r) k =
      abs_fsixWindowDiscrepancy w x r P Xb k / Xb := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [logarithmicRootModelWeight,abs_observedTailPrimeWeight,abs_fsixWindowDiscrepancy,fsixWindowWeight]
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hT : 0 < (k : ℝ) / P := div_pos hk' hP
    rw [logarithmicRootModelWeight, earlyModulusDensity]
    have he : (k : ℝ) / P * (LpfBaselineRootPhases.smoothModulusWeight r ((k : ℝ) / P) / ((k : ℝ) / P)) =
        LpfBaselineRootPhases.smoothModulusWeight r ((k : ℝ) / P) := by
      field_simp [hP.ne',hk'.ne']
    rw [he]
    unfold abs_observedTailPrimeWeight abs_fsixWindowDiscrepancy fsixWindowWeight
    field_simp [hXb.ne', hk'.ne'] <;> ring


theorem abs_normalized_weighted_rough_discrepancy_le (w : AbsCountFamily) (x r : ℝ) {P Xb E : ℝ}
    (hP : 0 < P) (hXb : 0 < Xb) (U : Finset ℕ) (X z : ℕ)
    (hE : |∑ u ∈ U, weightedRoughSum (abs_fsixWindowDiscrepancy w x r P Xb) X u z| ≤ E) :
    |∑ u ∈ U, weightedRoughSum
      (fun k => abs_observedTailPrimeWeight w x r P k / Xb - logarithmicRootModelWeight P (earlyModulusDensity r) k)
      X u z| ≤ E / Xb := by
  have he : (fun k => abs_observedTailPrimeWeight w x r P k / Xb -
      logarithmicRootModelWeight P (earlyModulusDensity r) k) = fun k => abs_fsixWindowDiscrepancy w x r P Xb k / Xb :=
    funext fun k => abs_early_observed_model_discrepancy w x r hP hXb
  rw [he]
  simp only [weightedRoughSum, ← Finset.sum_div, abs_div, abs_of_pos hXb]
  exact div_le_div_of_nonneg_right hE hXb.le


theorem abs_full_modulus_typei_discrepancy_eq (w : AbsCountFamily) (x Xb : ℝ) {r P : ℝ}
    (hr : 1 < r) (hP : 0 < P) (D : ℕ) :
    (∑ d ∈ Finset.Ioc 0 D, |∑ n ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter (fun n => d ∣ n),
      abs_fsixWindowDiscrepancy w x r P Xb n|) = abs_smoothRootTypeIDiscrepancy w x r P Xb D := by
  unfold abs_smoothRootTypeIDiscrepancy
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  change (∑ n ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter (fun n => d ∣ n), abs_fsixWindowDiscrepancy w x r P Xb n) =
    ∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun n => d ∣ n), abs_fsixWindowDiscrepancy w x r P Xb n
  symm
  apply Finset.sum_subset
  · intro n hn
    have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hi.1, hi.2⟩,
      (Finset.mem_filter.mp hn).2⟩
  · intro n hn hN
    have hle : n ≤ ⌊P⌋₊ := by
      by_contra hh
      exact hN (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨lt_of_not_ge hh, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2⟩, (Finset.mem_filter.mp hn).2⟩)
    have hScale : (n : ℝ) / P ≤ 1 := (div_le_one hP).2
      ((show (n : ℝ) ≤ (⌊P⌋₊ : ℝ) by exact_mod_cast hle).trans (Nat.floor_le hP.le))
    have hz := (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _
      (show (n : ℝ) / P ∉ Ioo 1 (r ^ 2) from fun ht => (not_lt_of_ge hScale) ht.1)
    simp only [abs_fsixWindowDiscrepancy,fsixWindowWeight,hz,zero_mul]

set_option maxHeartbeats 1600000 in


theorem abs_early_normalized_rough_comparison_of_source_power (w : AbsCountFamily)
    {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hd : 0 < d) (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      let P := x ^ α
      let X := ⌊2 * P⌋₊
      let Xb := w.mass * x
      let A (k : ℕ) := abs_observedTailPrimeWeight w x r P k / Xb
      let M := logarithmicRootModelWeight P (earlyModulusDensity r)
      4 * x ≤ P → ∀ z : ℕ, 1 < z →
      (∀ q ∈ crossingHeads ⌊x ^ (α - 1 + 2 * ν)⌋₊ (z - 1),
        x ^ (α - 1 + 2 * ν) ≤ (q : ℝ) ∧ (q : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν)) →
      ∀ U : Finset ℕ, (∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ x ^ (3 / 2 - α - 3 * ν)) →
        |∑ u ∈ U, weightedRoughSum (fun k => A k - M k) X u z| ≤ η := by
  let I := w.mass
  let ψ := LpfBaselineRootPhases.smoothModulusWeight r
  have hψ := LpfBaselineRootPhases.smoothModulusWeight_properties hr
  have hs : Function.support ψ ⊆ Ioc 1 2 := by
    intro t ht
    have h : t ∈ Ioo (1 : ℝ) (r ^ 2) := not_not.mp fun he => ht (hψ.2.2 _ he)
    exact ⟨h.1,h.2.le.trans hr₂⟩
  have hFund := abs_rough_prefix_of_two_power_savings ψ hψ.1 hs (C := 4) (A := 1)
    (by norm_num) zero_lt_one hd
  have hGone := (tendsto_rpow_neg_atTop (show 0 < d / 2 by positivity)).const_mul (2 / I)
  rw [mul_zero] at hGone
  have hSmall := hGone.eventually_lt_const hη
  filter_upwards [eventually_gt_atTop (8 : ℝ), hTypeI, hTypeII, hFund, hSmall] with x hx hIType hIIType hF hηx
  intro α hα P X Xb A M hPx z hz hZ U hU
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 8).trans hx
  have hx₀ := zero_lt_one.trans hx₁
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hXP : (X : ℝ) ≤ 2 * P := Nat.floor_le (by positivity)
  have hPP : P ≤ x ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le (hα.2.trans (by norm_num))
  have hX₂ : (4 : ℝ) ≤ x ^ (2 : ℕ) := calc
    _ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hx]) 2
  have hXt : 2 * (X : ℝ) ≤ x ^ (4 : ℝ) := by
    change 2 * (X : ℝ) ≤ x ^ ((4 : ℕ) : ℝ)
    rw [Real.rpow_natCast]
    nlinarith only [hXP,hPP,mul_nonneg (sub_nonneg.mpr hX₂) (sq_nonneg x)]
  have hDiff (k : ℕ) : abs_realRootWindowError w x Xb k * ψ ((k : ℝ) / P) * Real.log (k : ℝ) =
      abs_fsixWindowDiscrepancy w x r P Xb k := by
    unfold abs_realRootWindowError abs_fsixWindowDiscrepancy fsixWindowWeight ψ
    ring
  have hResult := hF α hα ν ⟨hν.le,hν'⟩ hPx hXt z hz hZ U hU (fun _ => 1) (abs_realRootWindowError w x Xb)
    (fun _ _ => by norm_num) hIIType
  have hSource : (∑ e ∈ Finset.Ioc 0 ⌊x ^ (1 / 2 - ν)⌋₊,
      |∑ k ∈ (Finset.Ioc 0 X).filter (fun k => e ∣ k),
        abs_realRootWindowError w x Xb k * ψ ((k : ℝ) / P) * Real.log (k : ℝ)|) ≤ x ^ (1 - d) := by
    simp only [hDiff]
    exact (abs_full_modulus_typei_discrepancy_eq w x Xb hr hP _).trans_le (hIType α hα)
  have hR := hResult hSource
  change |∑ u ∈ U, (1 : ℝ) * weightedRoughSum
    (fun k => abs_realRootWindowError w x Xb k * ψ ((k : ℝ) / P) * Real.log (k : ℝ)) X u z| ≤ _ at hR
  have hRaw : |∑ u ∈ U, weightedRoughSum (abs_fsixWindowDiscrepancy w x r P Xb) X u z| ≤
      2 * x ^ (1 - d / 2) := by simpa only [hDiff,one_mul] using hR
  have h := abs_normalized_weighted_rough_discrepancy_le w x r hP hXb U X z hRaw
  refine h.trans ?_
  have hPow : x ^ (1 - d / 2) = x ^ (-(d / 2)) * x := calc
    _ = x ^ (-(d / 2) + 1) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add hx₀, Real.rpow_one]
  have he : 2 * x ^ (1 - d / 2) / Xb = 2 / I * x ^ (-(d / 2)) := by
    rw [hPow]
    change 2 * (x ^ (-(d / 2)) * x) / (I * x) = 2 / I * x ^ (-(d / 2))
    field_simp [show I ≠ 0 from hI.ne',hx₀.ne'] <;> ring
  rw [he]
  exact hηx.le


theorem abs_sixth_branch_typeII_of_common_source (w : AbsCountFamily) {x Xb ν E : ℝ}
    (hx : 1 < x) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (hType : FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x Xb k : ℂ)) x ν 1 E) :
    abs_SixthBranchTypeII w x Xb ν E := by
  intro M N hN hMN hProduct α β _ hl hu S T hS hT a b ha hb hSq
  let T' := T.filter (fun n => b n ≠ 0)
  have hT' (n : ℕ) (hn : n ∈ T') : Squarefree n ∧ (n : ℝ) ∈ Set.Icc N (2 * N) := by
    obtain ⟨hnT, hnb⟩ := Finset.mem_filter.mp hn
    exact ⟨hSq n hnT hnb, hT n hnT⟩
  have ha' (m : ℕ) (hm : m ∈ S) : ‖a m‖ ≤ 1 * (m.divisors.card : ℝ) ^ 2 := by
    have hm₀ : 0 < m := by
      exact_mod_cast (zero_lt_one.trans_le (hN.trans hMN)).trans (hS m hm).1
    have hCard : 1 ≤ m.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm₀.ne'⟩
    have hR : (1 : ℝ) ≤ m.divisors.card := by exact_mod_cast hCard
    exact (ha m hm).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (Nat.cast_nonneg m.divisors.card : 0 ≤ (m.divisors.card : ℝ))])
  have hE := sixth_typeII_exponents_at_double_index hx hν hν' hl hu
  have h := hType M N hN hMN hProduct hE.1 hE.2 S T' hS hT' a b ha'
    (fun n hn => hb n (Finset.mem_filter.mp hn).1)
  have hSum (m : ℕ) :
      (∑ n ∈ T', a m * b n * (abs_realRootWindowError w x Xb (m * n) : ℂ)) =
        ∑ n ∈ T, a m * b n * (abs_realRootWindowError w x Xb (m * n) : ℂ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro n hn hNot
    have hn₀ : b n = 0 := not_not.mp fun hn₁ => hNot (Finset.mem_filter.mpr ⟨hn, hn₁⟩)
    simp only [hn₀, mul_zero, zero_mul]
  simpa only [hSum] using h


set_option maxHeartbeats 1800000 in
theorem abs_strict_prime_window_of_source_typeII {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (w : AbsCountFamily) {x α l u ν Xb C E : ℝ}
      (hx : 1 < x) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
      (hStep : Real.log 2 ≤ ν / 4 * Real.log x)
      (hα : 1 ≤ α) (hPx : 4 * x ≤ x ^ α) (hl : α - 1 + 3 * ν ≤ l) (hu : u ≤ (2 - α) / 3 - 2 * ν)
      (hC : 0 ≤ C) (hE : 0 ≤ E) (hX : (⌊2 * x ^ α⌋₊ : ℝ) ≤ x ^ C)
      (hpBound : ∀ p ∈ (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime, ((p + 1 : ℕ) : ℝ) ≤ x ^ C)
      (hType : abs_SixthBranchTypeII w x Xb ν E),
      let P := x ^ α
      |sixthObservedStrictWindow x α l u
        (fun n => fsixWindowWeight r P n * w.val x n) -
        Xb * sixthRootModelStrictWindow r x α l u| ≤
          (8 * ((C + 1) * Real.log x + Real.log 4) + 4) *
            (Real.exp C * ((2 : ℝ) * (Nat.log 2 ⌊2 * P⌋₊ + 1 : ℕ) *
              (A * (1 + |Real.log P|) * E))) := by
  let ψ (t : ℝ) : ℂ := LpfBaselineRootPhases.smoothModulusWeight r t
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp
    (LpfBaselineRootPhases.smoothModulusWeight_properties hr).1
  have hs : Function.support ψ ⊆ Set.Icc (1 : ℝ) 2 := by
    intro t ht
    have ht' := not_not.mp fun h => ht (by
      simpa only [ψ, Complex.ofReal_zero] using congrArg Complex.ofReal
        ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 t h))
    exact ⟨ht'.1.le, ht'.2.le.trans hr₂⟩
  obtain ⟨A, hA, hLog⟩ := LpfBaselineRootPhases.norm_log_smoothed_modulus_bilinear_le ψ hψ zero_lt_one hs
  refine ⟨A, hA, ?_⟩
  intro w x α l u ν Xb C E hx hν hν' hStep hα hPx hl hu hC hE hX hpBound hType P
  have hP : 0 < P := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  let X := ⌊2 * P⌋₊
  let S := (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime
  let R := (squarefreeMobiusFactors X).image (fun s => s.1 * s.2)
  let W (k : ℕ) : ℂ := abs_fsixWindowDiscrepancy w x r P Xb k
  let E₀ := A * (1 + |Real.log P|) * E
  have hE₀ : 0 ≤ E₀ := mul_nonneg (mul_nonneg hA.le (by positivity)) hE
  refine abs_f_six_actual_strict_window_typeII w hx hr hr₂ hC hX hpBound ?_
  intro supportWeight supportPrimes supportCofactors a b ha hb
  have hS (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ X := by
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have huα : u ≤ α := by linarith only [hu, hα, hν]
    have hp' : (p : ℝ) ≤ x ^ u := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) u)).mp
      (Finset.mem_Ioc.mp hpI).2
    refine ⟨hpP.pos, Nat.le_floor ?_⟩
    exact (hp'.trans (Real.rpow_le_rpow_of_exponent_le hx.le huα)).trans (by linarith only [hP])
  have hW (k : ℕ) (hk : W k ≠ 0) : P < (k : ℝ) ∧ (k : ℝ) ≤ 2 * P := by
    have h := abs_fsix_window_discrepancy_support w x Xb hr hP (show abs_fsixWindowDiscrepancy w x r P Xb k ≠ 0 from
      fun h => hk (by simp [W, h]))
    exact ⟨h.1, h.2.le.trans (mul_le_mul_of_nonneg_right hr₂ hP.le)⟩
  change ‖∑ m ∈ R, ∑ p ∈ S, a m * b p * W (p * m)‖ ≤ (2 : ℝ) * (Nat.log 2 X + 1 : ℕ) * E₀
  have hComm : (∑ m ∈ R, ∑ p ∈ S, a m * b p * W (p * m)) =
      ∑ m ∈ R, ∑ p ∈ S, a m * b p * W (m * p) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Nat.mul_comm]
  rw [hComm]
  refine norm_bilinear_window_of_dyadic_bounds R S hP hE₀ hS a b W hW ?_
  intro j hj Q M y hy
  let N : ℝ := 2 ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let T := R.filter (fun (m : ℕ) => y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * y)
  by_cases hQ₀ : Q.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hQ₀
    have hpS : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hpS
    have hL : x ^ l < (p₀ : ℝ) := (Nat.floor_lt (Real.rpow_nonneg (by linarith) l)).mp (Finset.mem_Ioc.mp hpI).1
    have hU : (p₀ : ℝ) ≤ x ^ u := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) u)).mp (Finset.mem_Ioc.mp hpI).2
    have hWithin (p : ℕ) (hp : p ∈ Q) : N ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * N :=
      dyadic_prime_cell_range hp (hS p (Finset.mem_filter.mp hp).1).1
    have hy' : y = P / (2 * N) ∨ y = P / N := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · right
        change y = 2 * (P / (2 * N)) at hy
        rw [hy]
        field_simp [hN₀.ne'] <;> ring
    have hPx' : 2 * x ≤ P := by linarith only [hPx, zero_lt_one.trans hx]
    have hProd : 2 * x ≤ y * N := by
      rcases hy' with h | h
      · rw [h, show P / (2 * N) * N = P / 2 by field_simp [hN₀.ne'] <;> ring]
        linarith only [hPx]
      · rw [h,div_mul_cancel₀ _ hN₀.ne']
        exact hPx'
    obtain ⟨hα', hyN, hβ, hβ'⟩ := strict_prime_dyadic_typeII_exponents hx hν hν' hStep hα hPx' hl hu
      (show P = x ^ α from rfl) hN₀ hL hU (hWithin p₀ hp₀).1 (hWithin p₀ hp₀).2 hy'
    have hM (m : ℕ) (hm : m ∈ T) : 0 < m := by
      have hm' : 0 < (m : ℝ) := lt_trans (lt_of_lt_of_le hN₀ hyN) (Finset.mem_filter.mp hm).2.1
      exact_mod_cast hm'
    have hQN (p : ℕ) (hp : p ∈ Q) : 0 < p := (hS p (Finset.mem_filter.mp hp).1).1
    have hRaw (c d : ℕ → ℂ) (hc : ∀ m ∈ T, ‖c m‖ ≤ (m.divisors.card : ℝ))
        (hd : ∀ p ∈ Q, ‖d p‖ ≤ 1) :
        ‖∑ m ∈ T, ∑ p ∈ Q, c m * d p * (abs_realRootWindowError w x Xb (m * p) : ℂ)‖ ≤ E :=
      hType y N hN hyN hProd hα' hβ hβ' T Q
        (fun _ hm => (Finset.mem_filter.mp hm).2) hWithin c d hc hd
        (fun p hp _ => ((Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).2).squarefree)
    have h := hLog T Q (fun m => (m.divisors.card : ℝ)) (fun _ => 1) hM hQN
      (fun m p => (abs_realRootWindowError w x Xb (m * p) : ℂ)) P E hP hE hRaw a b
      (fun m hm => ha m (Finset.mem_filter.mp hm).1) (fun p hp => hb p (Finset.mem_filter.mp hp).1)
    change ‖∑ m ∈ T, ∑ p ∈ Q, a m * b p * W (m * p)‖ ≤ E₀
    have hEq : (∑ m ∈ T, ∑ p ∈ Q, a m * b p * W (m * p)) =
        ∑ m ∈ T, ∑ p ∈ Q, a m * b p * (abs_realRootWindowError w x Xb (m * p) : ℂ) *
          ψ (((m : ℝ) * p) / P) * (Real.log ((m : ℝ) * p) : ℂ) := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      change a m * b p * ((abs_fsixWindowDiscrepancy w x r P Xb (m * p) : ℝ) : ℂ) = _
      unfold abs_fsixWindowDiscrepancy fsixWindowWeight abs_realRootWindowError ψ
      push_cast
      ring
    rw [hEq]
    exact h
  · have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ₀
    rw [he]
    simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact hE₀


theorem abs_early_strict_children_normalized_of_perron (w : AbsCountFamily) {x α r Xb E : ℝ}
    (hx : 1 < x) (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hXb : 0 < Xb) (l u : ℝ)
    (hE : |sixthObservedStrictWindow x α l u (abs_fsixWindowDiscrepancy w x r (x ^ α) Xb)| ≤ E) :
    let P := x ^ α
    let X := ⌊2 * P⌋₊
    let zl := ⌊x ^ l⌋₊ + 1
    let zu := ⌊x ^ u⌋₊ + 1
    let A (n : ℕ) := abs_observedTailPrimeWeight w x r P n / Xb
    let M := logarithmicRootModelWeight P (earlyModulusDensity r)
    earlyPrimeChildren M X zl zu true ≤ earlyPrimeChildren A X zl zu true + E / Xb := by
  intro P X zl zu A M
  have hP : 0 < P := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  let Δ := abs_fsixWindowDiscrepancy w x r P Xb
  have hFin : sixthObservedStrictWindow x α l u Δ =
      ∑ p ∈ earlyPrimeEdges zl zu, weightedRoughSum Δ X p (p + 1) := by
    unfold sixthObservedStrictWindow
    have hZ : earlyPrimeEdges zl zu = (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime :=
      early_prime_edges_of_power_cutoffs x l u
    rw [hZ]
    apply Finset.sum_congr rfl
    intro p hp
    exact strict_window_eq_rough_sum_of_support hx hr₂ (Finset.mem_filter.mp hp).2 Δ
      (fun n hn => abs_fsix_window_discrepancy_support w x Xb hr hP hn)
  have hD : (fun k => A k - M k) = fun k => Δ k / Xb :=
    funext fun k => abs_early_observed_model_discrepancy w x r hP hXb
  have hSum : earlyPrimeChildren A X zl zu true - earlyPrimeChildren M X zl zu true =
      (sixthObservedStrictWindow x α l u Δ) / Xb := by
    change (∑ p ∈ earlyPrimeEdges zl zu, weightedRoughSum A X p (p + 1)) -
      (∑ p ∈ earlyPrimeEdges zl zu, weightedRoughSum M X p (p + 1)) = _
    rw [hFin, ← Finset.sum_sub_distrib]
    apply Eq.trans (Finset.sum_congr rfl fun p _ => (weighted_rough_sum_discrepancy A M X p (p + 1)).symm)
    rw [hD]
    simp only [weightedRoughSum, Finset.sum_div]
  have hLower := div_le_div_of_nonneg_right (abs_le.mp hE).1 hXb.le
  rw [neg_div, ← hSum] at hLower
  linarith only [hLower]


theorem abs_early_normalized_observed_support (w : AbsCountFamily) (x : ℝ) {r P Xb : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hP : 0 < P) {k : ℕ}
    (hk : abs_observedTailPrimeWeight w x r P k / Xb ≠ 0) :
    P ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * P := by
  have hm : LpfBaselineRootPhases.smoothModulusWeight r ((k : ℝ) / P) ≠ 0 := by
    intro hh
    apply hk
    simp [abs_observedTailPrimeWeight,fsixWindowWeight,hh]
  have hMem : ((k : ℝ) / P) ∈ Ioo (1 : ℝ) (r ^ 2) :=
    not_not.mp fun h => hm ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 _ h)
  refine ⟨?_, ((div_lt_iff₀ hP).mp hMem.2).le.trans (mul_le_mul_of_nonneg_right hr₂ hP.le)⟩
  simpa only [one_mul] using ((lt_div_iff₀ hP).mp hMem.1).le


theorem abs_early_first_two_observed_windows_of_power (w : AbsCountFamily)
    (hw : True) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hd : 0 < d) (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) ((8 - 18 * ν) / 7), 4 * x ≤ x ^ α →
      let P := x ^ α
      let X := ⌊2 * P⌋₊
      let Xb := w.mass * x
      let A (k : ℕ) := abs_observedTailPrimeWeight w x r P k / Xb
      let L := ∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, A p
      (α ≤ 17 / 16 → L ≤ (1 + earlyDeficiencyFirst α + 120 * ν) * Real.log r + 4 * η) ∧
      L ≤ (1 + earlyDeficiencySecond α + 40 * ν) * Real.log r + 2 * η := by
  let ψ := earlyModulusDensity r
  let ψ' := deriv ψ
  obtain ⟨B,hB,hLeft,hRight,hψ,hC,hD,hBnd⟩ := early_modulus_density_model_inputs hr hr₂
  have hν₁ : ν ≤ 1 / 100 := hν'.trans (by norm_num)
  have hC₁ := early_first_prime_model_eventually_upper hB hη hν hν₁ ψ ψ' hLeft hRight hψ hC hD hBnd
  have hC₂ := early_second_prime_model_eventually_upper hB hη ⟨hν.le,hν₁⟩ ψ ψ' hLeft hRight
    (fun t ht => (hψ t ht).1) hC hD hBnd
  have hE := abs_early_normalized_rough_comparison_of_source_power w hr hr₂ hν (hν'.trans (by norm_num))
    hd hη hI hTypeI hTypeII
  have hMass : (∫ t in (1 : ℝ)..2, ψ t) = Real.log r := early_modulus_density_log_mass hr hr₂
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC₁, hC₂, hE] with x hx hC₁ hC₂ hE
  intro α hα hPx P X Xb A L
  have hx₀ := zero_lt_one.trans hx
  have hα₀ : α ∈ Icc (1 : ℝ) (7 / 6) := ⟨hα.1, by linarith only [hα.2,hν]⟩
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hA (n : ℕ) : 0 ≤ A n := div_nonneg (abs_fsix_observed_weight_nonneg w hw hx₀ hr P n) hXb.le
  have hSupp (n : ℕ) (hn : A n ≠ 0) : P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * P :=
    abs_early_normalized_observed_support w x hr hr₂ hP hn
  obtain ⟨hz,hz'⟩ := early_long_cutoff_crossing hx hα.2 hν'
  have hU := hE α ⟨hα.1,hα₀.2.trans (by norm_num)⟩ hPx _ hz hz'
  obtain ⟨h₀,h₁⟩ := first_two_cutoff_prefix_comparisons hx hα₀ hν hν' A
    (logarithmicRootModelWeight P ψ) X hU
  refine ⟨fun hα₁ => ?_,?_⟩
  · have h := hC₁ α ⟨hα.1,hα₁⟩ A hA hSupp h₀ h₁
    rw [hMass] at h
    unfold L earlyDeficiencyFirst
    nlinarith only [h]
  · have h := hC₂ α hα₀ A hA (fun n hn => (hSupp n hn).1) h₀
    rw [hMass] at h
    exact h


theorem abs_early_strict_observed_children_of_power (w : AbsCountFamily)
    {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (hd : 0 < d) (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4), 4 * x ≤ x ^ α →
      ∀ l u : ℝ, α - 1 + 3 * ν ≤ l → u ≤ (2 - α) / 3 - 2 * ν →
      let P := x ^ α
      let X := ⌊2 * P⌋₊
      let Xb := w.mass * x
      let zl := ⌊x ^ l⌋₊ + 1
      let zu := ⌊x ^ u⌋₊ + 1
      let A (k : ℕ) := abs_observedTailPrimeWeight w x r P k / Xb
      let M := logarithmicRootModelWeight P (earlyModulusDensity r)
      earlyPrimeChildren M X zl zu true ≤ earlyPrimeChildren A X zl zu true + η := by
  obtain ⟨C,hC,hStrict⟩ := abs_strict_prime_window_of_source_typeII hr hr₂
  have hStep := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / (ν / 4))
  have hLoss := f_six_dyadic_perron_loss_eventually (C := 4) (by norm_num) hC hd
  let I := w.mass
  have hGone := (tendsto_rpow_neg_atTop (show 0 < d / 2 by positivity)).const_mul I⁻¹
  rw [mul_zero] at hGone
  have hTiny := hGone.eventually_lt_const hη
  filter_upwards [eventually_gt_atTop (4 : ℝ),hStep,hTypeII,hLoss,hTiny] with x hx hStep hInput hLoss hTiny
  intro α hα hPx l u hl hu P X Xb zl zu A M
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 4).trans hx
  have hx₀ := zero_lt_one.trans hx₁
  have hL := Real.log_pos hx₁
  have hStep' : Real.log 2 ≤ ν / 4 * Real.log x := by
    rw [mul_comm]
    exact (div_le_iff₀ (show 0 < ν / 4 by positivity)).mp hStep
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hPow₂ : x ^ (2 : ℕ) ≤ x ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le (by norm_num)
  have hX : (X : ℝ) ≤ x ^ (4 : ℝ) := calc
    _ ≤ 2 * P := Nat.floor_le (by positivity)
    _ ≤ x ^ (4 : ℝ) := by
      have hP₂ : P ≤ x ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx₁.le (hα.2.trans (by norm_num))
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith only [hP₂, mul_nonneg (show 0 ≤ x ^ (2 : ℕ) - 2 by nlinarith only [hx, sq_nonneg (x-4)]) (sq_nonneg x)]
  have hpBound (p : ℕ) (hp : p ∈ (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime) :
      ((p + 1 : ℕ) : ℝ) ≤ x ^ (4 : ℝ) := by
    have hU : u ≤ 1 := by linarith only [hu,hα.1,hν]
    have hp' : (p : ℝ) ≤ x := calc
      _ ≤ x ^ u := (Nat.le_floor_iff (Real.rpow_nonneg hx₀.le _)).mp
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁.le hU
    push_cast
    refine (add_le_add_left hp' 1).trans ?_
    exact (show x + 1 ≤ x ^ (2 : ℕ) by nlinarith only [hx,sq_nonneg (x - 4)]).trans hPow₂
  have hType := abs_sixth_branch_typeII_of_common_source w hx₁ hν.le (hν'.trans (by norm_num)) hInput
  have hRaw := hStrict w hx₁ hν.le hν' hStep' hα.1 hPx hl hu (C := 4)
    (by norm_num) (Real.rpow_nonneg hx₀.le (1 - d)) hX hpBound hType
  dsimp only at hRaw
  rw [abs_fsix_strict_model_subtraction w hx₁] at hRaw
  have hAbsLog : |Real.log P| ≤ |Real.log (x ^ (5 / 4 : ℝ))| := by
    dsimp only [P]
    rw [Real.log_rpow hx₀,Real.log_rpow hx₀,
      abs_of_nonneg (mul_nonneg (zero_le_one.trans hα.1) hL.le),
      abs_of_nonneg (mul_nonneg (by norm_num) hL.le)]
    exact mul_le_mul_of_nonneg_right hα.2 hL.le
  have hBudget : |sixthObservedStrictWindow x α l u (abs_fsixWindowDiscrepancy w x r P Xb)| ≤
      x ^ (1 - d / 2) := by
    refine hRaw.trans (le_trans ?_ (hLoss (5 / 4) (by norm_num) X hX))
    have hLog4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    gcongr
  have h := abs_early_strict_children_normalized_of_perron w hx₁ hr hr₂ hXb l u hBudget
  have hQ : x ^ (1 - d / 2) / Xb ≤ η := by
    have hi : I ≠ 0 := hI.ne'
    calc
      _ = I⁻¹ * x ^ (-(d / 2)) := by
        change x ^ (1 - d / 2) / (I * x) = _
        rw [sub_eq_add_neg,Real.rpow_add hx₀,Real.rpow_one]
        field_simp [hi,hx₀.ne']
      _ ≤ _ := hTiny.le
  exact h.trans (add_le_add_right hQ _)


theorem abs_early_third_observed_window_of_power (w : AbsCountFamily)
    (hw : True) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (5 * 10 ^ 12)) (hd : 0 < d) (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (8 / 7 : ℝ) (7 / 6 - 3 * ν), 4 * x ≤ x ^ α →
      let P := x ^ α
      let Xb := w.mass * x
      let A (k : ℕ) := abs_observedTailPrimeWeight w x r P k / Xb
      (∑ p ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter Nat.Prime, A p) ≤
        (1 + earlyDeficiencyThird α + 40 * ν) * Real.log r + 7 * η := by
  let ψ := earlyModulusDensity r
  let ψ' := deriv ψ
  obtain ⟨B,hB,hLeft,hRight,hψ,hC,hD,hBnd⟩ := early_modulus_density_model_inputs hr hr₂
  have hν₁ : ν ≤ 1 / 1000 := hν'.trans (by norm_num)
  have hC₁ := early_third_prime_model_eventually_upper hB hη ⟨hν.le,hν'⟩ ψ ψ' hLeft hRight hψ hC hD hBnd
  have hLoss := early_strict_child_model_eventually_loss hB hη ψ hLeft hψ
  have hE := abs_early_normalized_rough_comparison_of_source_power w hr hr₂ hν (hν₁.trans (by norm_num))
    hd hη hI hTypeI hTypeII
  have hS := abs_early_strict_observed_children_of_power w hr hr₂ hν (hν₁.trans (by norm_num)) hd hη hI hTypeII
  have hMass : (∫ t in (1 : ℝ)..2, ψ t) = Real.log r := early_modulus_density_log_mass hr hr₂
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC₁,hLoss,hE,hS] with x hx hC₁ hLoss hE hS
  intro α hα hPx P Xb A
  have hx₀ := zero_lt_one.trans hx
  have hα₀ : α ∈ Icc (8 / 7 : ℝ) (7 / 6) := ⟨hα.1, by linarith only [hα.2,hν]⟩
  have hα₁ : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨(by norm_num : (1 : ℝ) ≤ 8 / 7).trans hα.1,hα₀.2.trans (by norm_num)⟩
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hA (n : ℕ) : 0 ≤ A n := div_nonneg (abs_fsix_observed_weight_nonneg w hw hx₀ hr P n) hXb.le
  have hSupp (n : ℕ) (hn : A n ≠ 0) : P ≤ (n : ℝ) := (abs_early_normalized_observed_support w x hr hr₂ hP hn).1
  let a := α - 1 + 3 * ν
  let σ := (2 - α) / 3 - 2 * ν
  let X := ⌊2 * P⌋₊
  let M := logarithmicRootModelWeight P ψ
  let zₐ := ⌊x ^ a⌋₊ + 1
  let zσ := ⌊x ^ σ⌋₊ + 1
  obtain ⟨hz,hz'⟩ := early_third_cutoff_crossing hx hα₀.2 hν.le hν₁
  have hU := hE α hα₁ hPx _ hz hz'
  obtain ⟨h₀,h₁,h₂⟩ := third_cutoff_prefix_comparisons hx hα hν hν₁ A M X hU
  have h₃ := hS α hα₁ hPx a σ le_rfl le_rfl
  have hLog := (early_third_cutoffs hx hα₀ ⟨hν.le,hν'⟩).2.2.1
  have hLeap := hLoss α ⟨hα₁.1,hα₀.2⟩ zₐ zσ hLog
  have h := hC₁ α hα₀ A hA hSupp h₀ h₁ h₂ h₃ hLeap
  rw [hMass] at h
  unfold earlyDeficiencyThird earlyDeficiencySecond
  nlinarith only [h]


theorem abs_early_prime_window_le_rough (w : AbsCountFamily) (hw : True)
    {x r P : ℝ} (hx : 0 < x) (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hP : 0 < P)
    {z : ℕ} (hz : (z : ℝ) ≤ P) :
    (∑ p ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter Nat.Prime, abs_observedTailPrimeWeight w x r P p) ≤
      weightedRoughSum (abs_observedTailPrimeWeight w x r P) ⌊2 * P⌋₊ 1 z := by
  let W := abs_observedTailPrimeWeight w x r P
  unfold weightedRoughSum
  simp only [Nat.div_one,one_mul]
  let S := Finset.Ioc 0 ⌊2 * P⌋₊
  have hW : ∀ p, 0 ≤ W p := abs_fsix_observed_weight_nonneg w hw hx hr P
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hPrime : p.Prime
  · rw [if_pos hPrime]
    by_cases h : W p = 0
    · change W p ≤ if roughAt z p then W p else 0
      simp only [h,ite_self,le_refl]
    · have hBound := abs_early_normalized_observed_support w x hr hr₂ hP (Xb := 1) (by simpa only [div_one] using h)
      have hR : roughAt z p := by
        unfold roughAt
        right
        rw [hPrime.minFac_eq]
        exact_mod_cast hz.trans hBound.1
      rw [if_pos hR]
  · rw [if_neg hPrime]
    split_ifs
    · exact hW p
    · exact le_rfl


set_option maxHeartbeats 1800000 in
theorem abs_early_observed_window_linear_of_typei (w : AbsCountFamily) (hw : True)
    {r ν d : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν)
    (hν' : ν ≤ 1 / 1000) (hd : 0 < d) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d)) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      let P := x ^ α
      let Xb := w.mass * x
      (∑ p ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter Nat.Prime, abs_observedTailPrimeWeight w x r P p / Xb) ≤
        6 * Real.log r := by
  let q := (3 : ℝ) - 6 * ν
  let z (x : ℝ) := ⌊x ^ (1 / 6 : ℝ)⌋₊
  let I := w.mass
  have hν₀ : ν ≤ 1 / 100 := hν'.trans (by norm_num)
  have hq : 3 / 2 ≤ q := by dsimp only [q]; linarith only [hν']
  have hq₁ : q ≤ 3 := by dsimp only [q]; linarith only [hν]
  obtain ⟨C,hC,hUpper⟩ := abs_middle_observed_rough_window_sieve_bound hr hr₂ hν
    (show (0 : ℝ) < 1 / 32 by norm_num) hq hq₁
  have hz := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6))
  have hFloor : Tendsto (fun x : ℝ => Real.log (z x : ℝ) / Real.log x) atTop (nhds (1 / 6 : ℝ)) :=
    tendsto_log_integer_sieve_cutoff_ratio (by norm_num)
  have hErrI := (tendsto_rpow_neg_atTop hd).const_mul I⁻¹
  rw [mul_zero] at hErrI
  have hSmallI := hErrI.eventually_lt_const (div_pos (Real.log_pos hr) (by norm_num : (0 : ℝ) < 8))
  have hModel := (tendsto_tail_model_error_factor (5 / 4 : ℝ)).const_mul C
  rw [mul_zero] at hModel
  have hSmallM := hModel.eventually_lt_const (div_pos (Real.log_pos hr) (by norm_num : (0 : ℝ) < 8))
  filter_upwards [eventually_gt_atTop (1 : ℝ),hz.eventually hUpper,hTypeI,
    hFloor.eventually_const_lt (show (4 / 25 : ℝ) < 1 / 6 by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (20 * Real.log (r ^ (2 : ℕ))),
    hSmallI,hSmallM] with x hx hUpper hTypeI hFloor hR hSmallI hSmallM
  intro α hα P Xb
  have hx₀ := zero_lt_one.trans hx
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hPx : x ≤ P := by
    simpa only [P,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hα.1
  have hP₁ : 1 ≤ P := hx.le.trans hPx
  have hP₅ : P ≤ x ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hα.2
  let D := ⌊(z x : ℝ) ^ q⌋₊
  have hD := middle_rough_fixed_level_le hx.le hν₀
  have hDhalf : (D : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hν]))
  have hxHalf : x ^ (1 / 2 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hD₀ : (D : ℝ) ≤ P := hDhalf.trans (hxHalf.trans hPx)
  have hZ : (z x : ℝ) ≤ P := (Nat.floor_le (Real.rpow_nonneg hx₀.le _)).trans <|
    (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx.le
      (by norm_num : (1 / 6 : ℝ) ≤ 1)) : x ^ (1 / 6 : ℝ) ≤ x).trans hPx
  have hSmall : abs_smoothRootTypeIDiscrepancy w x r P Xb D ≤ x ^ (1 - d) := by
    refine le_trans ?_ (hTypeI α hα)
    unfold abs_smoothRootTypeIDiscrepancy
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2.trans (Nat.le_floor hD)⟩)
      (fun _ _ _ => abs_nonneg _)
  have hUpper := hUpper w hw hx₀ P Xb (x ^ (1 - d)) hP₁ hD₀ hXb.le hSmall
  have hR' : Real.log (r ^ (2 : ℕ)) ≤ Real.log x / 20 := by linarith only [hR]
  have hU := early_window_log_integral_upper hr hP hx hP₅ hR'
  have hLg := Real.log_pos hx
  have hDen : 0 < Real.log (z x : ℝ) := by
    have h := (lt_div_iff₀ hLg).mp hFloor
    linarith only [h,hLg]
  have hRoughFactor : 2 / q + ν ≤ 7 / 10 := by
    have hq' : 0 < q := by linarith only [hq]
    have hq₂ : (29 / 10 : ℝ) ≤ q := by dsimp only [q]; linarith only [hν']
    have hFrac : 2 / q ≤ 2 / (29 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq₂
    linarith only [hFrac,hν']
  have hM := tail_model_error_power_bound hx.le hPx hDhalf
  have hLogP : Real.log P ≤ 5 / 4 * Real.log x :=
    (Real.log_le_log hP hP₅).trans_eq (Real.log_rpow hx₀ _)
  have hMain : (∫ t in (1 : ℝ)..r ^ 2, earlyModulusDensity r t * Real.log (P * t)) *
      (2 / q + ν) / Real.log (z x : ℝ) ≤ (23 / 4 : ℝ) * Real.log r := by
    have hNonneg : 0 ≤ (13 / 10 : ℝ) * Real.log x * Real.log r := by have := Real.log_pos hr; positivity
    have hFactors : 0 ≤ 2 / q + ν := by positivity
    have h := mul_le_mul hU hRoughFactor hFactors hNonneg
    apply (div_le_iff₀ hDen).mpr
    have hFloor' := (lt_div_iff₀ hLg).mp hFloor
    have hB := mul_le_mul_of_nonneg_left hFloor'.le (show 0 ≤ (23 / 4 : ℝ) * Real.log r from by
      have := Real.log_pos hr
      positivity)
    nlinarith only [h,hB,mul_nonneg hLg.le (Real.log_pos hr).le]
  have hRem : x ^ (1 - d) / Xb ≤ Real.log r / 8 := by
    calc
      _ = I⁻¹ * x ^ (-d) := by
        change x ^ (1 - d) / (I * x) = _
        rw [sub_eq_add_neg, Real.rpow_add hx₀,Real.rpow_one]
        field_simp [hI.ne',hx₀.ne']
      _ ≤ _ := hSmallI.le
  have hModelRem : C * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
      Real.log r / 8 := by
    calc
      _ = C * ((1 + Real.log P) * (P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ))) := by ring
      _ ≤ C * ((1 + 5 / 4 * Real.log x) * x ^ (-7 / 64 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl hLogP) hM (by positivity) (by positivity)) hC.le
      _ ≤ _ := hSmallM.le
  let F := ∑ p ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter Nat.Prime, abs_observedTailPrimeWeight w x r P p
  have hObs := (abs_early_prime_window_le_rough w hw hx₀ hr hr₂ hP hZ).trans hUpper
  have hNorm := div_le_div_of_nonneg_right hObs hXb.le
  change F / Xb ≤ _ at hNorm
  simp only [add_div] at hNorm
  have hChange :
      (Xb * (∫ t in (1 : ℝ)..r ^ 2, earlyModulusDensity r t * Real.log (P * t)) *
        (2 / q + ν) / Real.log (z x : ℝ)) / Xb =
        (∫ t in (1 : ℝ)..r ^ 2, earlyModulusDensity r t * Real.log (P * t)) *
          (2 / q + ν) / Real.log (z x : ℝ) := by
    field_simp [hXb.ne',hDen.ne']
  have hChange' : (C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ)) / Xb =
      C * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) := by
    field_simp [hXb.ne']
  change F / Xb ≤ (Xb * (∫ t in (1 : ℝ)..r ^ 2,
    earlyModulusDensity r t * Real.log (P * t)) * (2 / q + ν) / Real.log (z x : ℝ)) / Xb +
      x ^ (1 - d) / Xb +
      (C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ)) / Xb at hNorm
  rw [hChange,hChange'] at hNorm
  rw [← Finset.sum_div]
  linarith only [hNorm,hMain,hRem,hModelRem]


theorem abs_early_prime_mass_le_smooth_windows (w : AbsCountFamily)
    (_hw : True) {x : ℕ} (hx : 1 < x) (_hSupport : True)
    {r b : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hb : 1 ≤ b)
    (hMesh : Real.log r / Real.log (x : ℝ) ≤ 1) :
    let δ := Real.log r / Real.log (x : ℝ)
    absPrimeSum w x (fun p => 8 * (x : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b) ≤
      ∑ j ∈ (logarithmicBlockIndices 1 b δ).filter (fun j => 4 * (x : ℝ) ≤ r ^ j),
        ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
          abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
  intro δ
  classical
  let keep := fun (p : ℕ) => 8 * (x : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b
  let P := LpfBaselineRootPhases.primeModuli x keep
  let J := (logarithmicBlockIndices 1 b δ).filter (fun j => 4 * (x : ℝ) ≤ r ^ j)
  let W (p : ℕ) := w.val (x : ℝ) p * Real.log (p : ℝ)
  have hP_iff (p : ℕ) : p ∈ P ↔ p ∈ Finset.Ioc x ((2 * x) ^ 2 + 1) ∧ p.Prime ∧ keep p := by
    unfold P LpfBaselineRootPhases.primeModuli
    simp only [Finset.mem_filter]
  have hx₀ : 0 < x := Nat.zero_lt_one.trans hx
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hPart (p : ℕ) (hp : p ∈ P) :
      W p = ∑ j ∈ J, abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
    have hpA : keep p := ((hP_iff p).mp hp).2.2
    have hxP : (x : ℝ) ≤ (p : ℝ) := by
      have hX : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
      linarith only [hX, hpA.1]
    have hCover := tail_modulus_windows_cover hxR hr (by norm_num : (0 : ℝ) ≤ 1) hb hMesh (by simpa only [Real.rpow_one] using hxP) hpA.2
    have hJ : J ⊆ tailModulusCoverIndices 1 b δ := by
      intro j hj
      have h := (Finset.mem_filter.mp hj).1
      rcases Finset.mem_Ioc.mp h with ⟨hj₀,hj₁⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.sub_le _ _).trans hj₀.le,hj₁⟩
    have hOne : (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) = 1 := by
      rw [show (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) =
          (∑ j ∈ tailModulusCoverIndices 1 b δ, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) from
        Finset.sum_subset hJ (fun j hj hn => ?_)]
      · exact hCover
      have hR : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
      apply (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2
      intro hMem
      have hUpper : (p : ℝ) ≤ 2 * r ^ j := ((div_lt_iff₀ hR).mp hMem.2).le.trans
        (mul_le_mul_of_nonneg_right hr₂ hR.le)
      have hBound : 4 * (x : ℝ) ≤ r ^ j := by linarith only [hUpper, hpA.1]
      have hLog : 0 < Real.log (x : ℝ) := Real.log_pos hxR
      have hrLog := Real.log_pos hr
      have hδ : 0 < δ := div_pos hrLog hLog
      have hPower : (x : ℝ) < r ^ j := by linarith only [hBound, (show (0 : ℝ) < x by positivity)]
      have hLogJ := Real.log_lt_log (zero_lt_one.trans hxR) hPower
      rw [Real.log_pow] at hLogJ
      have hjExp : 1 < (j : ℝ) * δ := by
        change 1 < (j : ℝ) * (Real.log r / Real.log (x : ℝ))
        rw [← mul_div_assoc]
        exact (lt_div_iff₀ hLog).mpr (by simpa only [one_mul] using hLogJ)
      exact hn (Finset.mem_filter.mpr ⟨(mem_logarithmic_block_indices (by norm_num) hb hδ j).mpr
        ⟨hjExp, (le_div_iff₀ hδ).mp ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hj).2)⟩,hBound⟩)
    calc
      _ = (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) * W p := by
        rw [hOne, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold W abs_observedTailPrimeWeight; ring
  change (∑ p ∈ P, W p) ≤ _
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hPart
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      let Q := Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊
      let f := abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j)
      have hPpos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
      have hPnonneg (p : ℕ) : 0 ≤ f p :=
        abs_observed_tail_prime_weight_nonneg w trivial hx₀ trivial hr (r ^ j) p
      have hSum : (∑ p ∈ P, f p) = ∑ p ∈ P.filter (fun p => p ∈ Q), f p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro p hp hn
        exact abs_observed_tail_prime_weight_zero_outside w (x : ℝ) hPpos hr hr₂
          (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
      rw [hSum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hPnonneg p)
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpPrime, _⟩ := (hP_iff p).mp hpP
      exact Finset.mem_filter.mpr ⟨hpQ, hpPrime⟩

set_option maxHeartbeats 2900000 in
theorem abs_early_prime_band_of_uniform_analytic_power (w : AbsCountFamily)
    (_hw : True) (_hSupport : True)
    {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (5 * 10 ^ 12)) (hd : 0 < d) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    (hInitStrip : ∀ᶠ x : ℕ in atTop,
      absPrimeSum w x (fun p => p ≤ 8 * x) ≤ (η / 3) * (w.mass * (x : ℝ) * Real.log (x : ℝ))) :
    ∀ᶠ x : ℕ in atTop,
      let M := w.mass * (x : ℝ) * Real.log (x : ℝ)
      absPrimeSum w x (fun p => (p : ℝ) ≤ (x : ℝ) ^ (7 / 6 : ℝ)) ≤
        (1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 + 46 * ν + η) * M := by
  let I := w.mass
  let ε := η * Real.log r / 192
  let δ (x : ℝ) := Real.log r / Real.log x
  have hLogR := Real.log_pos hr
  have hε : 0 < ε := div_pos (mul_pos hη hLogR) (by norm_num)
  have hν₀ : ν ≤ 1 / 1000 := hν'.trans (by norm_num)
  have hW := abs_early_first_two_observed_windows_of_power w trivial hr hr₂ hν hν₀ hd hε hI hTypeI hTypeII
  have hC := abs_early_third_observed_window_of_power w trivial hr hr₂ hν hν' hd hε hI hTypeI hTypeII
  have hGap := abs_early_observed_window_linear_of_typei w trivial hr hr₂ hν hν₀ hd hI hTypeI
  have hS := early_full_coefficient_log_sum_eventually hr hν.le hν₀ (show 0 < η / 3 by positivity)
  have hMesh := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hc.eventually (hMesh.eventually_lt_const zero_lt_one),
    hInitStrip,hc.eventually hW,hc.eventually hC,hc.eventually hGap,hc.eventually hS]
    with x hx hMesh hInitial hW hC hGap hS
  intro M
  let X : ℝ := x
  let Xb := I * X
  let L := Real.log X
  let J := logarithmicBlockIndices 1 (7 / 6) (δ X)
  let T := J.filter (fun j => 4 * X ≤ r ^ j)
  have hxR : (1 : ℝ) < X := by change (1 : ℝ) < (x : ℝ); exact_mod_cast hx
  have hx₀ := zero_lt_one.trans hxR
  have hL : 0 < L := Real.log_pos hxR
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hδ : 0 < δ X := div_pos hLogR hL
  let F (j : ℕ) := ∑ p ∈ (Finset.Ioc 0 ⌊2 * r ^ j⌋₊).filter Nat.Prime,
    abs_observedTailPrimeWeight w X r (r ^ j) p / Xb
  let G (j : ℕ) := earlyFullBlockCoefficient ν ((j : ℝ) * δ X)
  have hPoint (j : ℕ) (hj : j ∈ T) : F j ≤ G j * Real.log r + 7 * ε := by
    let α := (j : ℝ) * δ X
    have hJ := (mem_logarithmic_block_indices (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hδ j).mp
      (Finset.mem_filter.mp hj).1
    have hα : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨hJ.1.le,hJ.2.trans (by norm_num)⟩
    have hP : X ^ α = r ^ j := fsix_geometric_scale hxR hr j
    have hp : 4 * X ≤ X ^ α := hP.symm ▸ (Finset.mem_filter.mp hj).2
    have hRewrite : F j = ∑ p ∈ (Finset.Ioc 0 ⌊2 * X ^ α⌋₊).filter Nat.Prime,
        abs_observedTailPrimeWeight w X r (X ^ α) p / Xb := by rw [hP]
    unfold G earlyFullBlockCoefficient
    rw [hRewrite]
    change _ ≤ (if α ≤ 17 / 16 then _ else _) * _ + _
    split_ifs with ha₁ ha₂ ha₃ ha₄
    · have hB₂ : α ≤ (8 - 18 * ν) / 7 := ha₁.trans (by linarith only [hν₀])
      have h := (hW α ⟨hα.1,hB₂⟩ hp).1 ha₁
      unfold earlyProfileFirst
      linarith only [h,hε,show (1 + earlyDeficiencyFirst α + 120 * ν) * Real.log r =
        ((1 + 120 * ν) + earlyDeficiencyFirst α) * Real.log r by ring]
    · have h := (hW α ⟨hα.1,ha₂⟩ hp).2
      unfold earlyProfileSecond
      linarith only [h,hε,show (1 + earlyDeficiencySecond α + 40 * ν) * Real.log r =
        ((1 + 40 * ν) + earlyDeficiencySecond α) * Real.log r by ring]
    · exact (hGap α hα).trans (le_add_of_nonneg_right (by positivity))
    · have h := hC α ⟨(not_le.mp ha₃).le,ha₄⟩ hp
      unfold earlyProfileThird
      convert h using 1 <;> ring
    · exact (hGap α hα).trans (le_add_of_nonneg_right (by positivity))
  have hG (j : ℕ) (hj : j ∈ J) : 0 ≤ G j := by
    let α := (j : ℝ) * δ X
    have h := (mem_logarithmic_block_indices (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hδ j).mp hj
    unfold G earlyFullBlockCoefficient
    change 0 ≤ (if α ≤ 17 / 16 then _ else _)
    split_ifs with ha₁ ha₂ ha₃ ha₄
    · unfold earlyProfileFirst
      have hF := early_deficiency_first_properties.2 α ⟨h.1.le,ha₁⟩
      linarith only [hF,hν]
    · unfold earlyProfileSecond
      have hN := early_deficiency_second_nonnegative ⟨h.1.le,h.2⟩
      linarith only [hN,hν]
    · norm_num
    · unfold earlyProfileThird
      have hN := early_deficiency_third_properties.2 α ⟨(not_le.mp ha₃).le,h.2⟩
      linarith only [hN,hν]
    · norm_num
  have hSum := Finset.sum_le_sum (fun j hj => hPoint j hj)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at hSum
  have hNormalize : (∑ j ∈ T, F j) / L ≤
      (∑ j ∈ J, G j * δ X) + ((T.card : ℝ) * (7 * ε)) / L := by
    apply (div_le_iff₀ hL).mpr
    have hC' : (∑ j ∈ T, G j) ≤ ∑ j ∈ J, G j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => hG j hj)
    have h := mul_le_mul_of_nonneg_right hC' hLogR.le
    have hδL : δ X * L = Real.log r := div_mul_cancel₀ _ hL.ne'
    rw [← Finset.sum_mul, add_mul, mul_assoc, hδL, div_mul_cancel₀ _ hL.ne']
    exact hSum.trans (add_le_add h le_rfl)
  have hCard : (T.card : ℝ) * δ X ≤ 7 / 6 := by
    have hT : T.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h := mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ J.card by exact_mod_cast hT) hδ.le
    have h' := (abs_le.mp (logarithmic_block_count_error (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 7 / 6) hδ)).2
    change δ X < 1 at hMesh
    change (J.card : ℝ) * δ X - (7 / 6 - 1) ≤ δ X at h'
    linarith only [h,h',hMesh]
  have hE : ((T.card : ℝ) * (7 * ε)) / L ≤ η / 3 := by
    have h := mul_le_mul_of_nonneg_left hCard (show 0 ≤ 7 * η / 192 by positivity)
    have he : ((T.card : ℝ) * (7 * ε)) / L = (7 * η / 192) * ((T.card : ℝ) * δ X) := by
      unfold ε δ L
      ring
    rw [he]
    linarith only [h,hη]
  let upper := (1 / 6 : ℝ) + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 + 46 * ν
  have hObs : (∑ j ∈ T, F j) / L ≤ upper + 2 * η / 3 := by
    change (∑ j ∈ J, G j * δ X) ≤ upper + η / 3 at hS
    linarith only [hNormalize,hS,hE]
  have hTail := abs_early_prime_mass_le_smooth_windows w trivial hx trivial
    hr hr₂ (by norm_num : (1 : ℝ) ≤ 7 / 6) hMesh.le
  let p := fun p : ℕ => (p : ℝ) ≤ X ^ (7 / 6 : ℝ)
  let q := fun p : ℕ => p ≤ 8 * x
  have hTail' : absPrimeSum w x (fun p' => p p' ∧ ¬q p') ≤ (upper + 2 * η / 3) * M := by
    have hT : absPrimeSum w x (fun p' => p p' ∧ ¬q p') ≤
        ∑ j ∈ T, ∑ a ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
          abs_observedTailPrimeWeight w X r (r ^ j) a := by
      refine (absPrimeSum_mono w x ?_).trans hTail
      rintro a ⟨ha,hq⟩
      have hh : 8 * x < a := lt_of_not_ge hq
      exact ⟨by exact_mod_cast hh,ha⟩
    have hTall : (∑ j ∈ T, ∑ a ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
        abs_observedTailPrimeWeight w X r (r ^ j) a) ≤ Xb * ∑ j ∈ T, F j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      unfold F
      rw [← Finset.sum_div, mul_div_cancel₀ _ hXb.ne']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨ha₀,ha₁⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp ha₀).1,(Finset.mem_Ioc.mp ha₀).2⟩,ha₁⟩
      · exact fun a _ _ => abs_fsix_observed_weight_nonneg w trivial hx₀ hr _ _
    exact hT.trans (hTall.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hObs) hXb.le).trans_eq (by
      change _ = (upper + 2 * η / 3) * (I * X * L)
      unfold Xb
      ring)))
  have hInit : absPrimeSum w x (fun p' => p p' ∧ q p') ≤ (η / 3) * M :=
    (absPrimeSum_mono w x (fun _ h => h.2)).trans hInitial
  change absPrimeSum w x p ≤ (upper + η) * M
  rw [absPrimeSum_partition w x p q]
  exact (add_le_add hInit hTail').trans_eq (by ring)

theorem abs_tail_prime_mass_le_smooth_windows (w : AbsCountFamily)
    (_hw : True) {x : ℕ} (hx : 1 < x) (_hSupport : True)
    {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) {z : ℕ} (hz : z ≤ x)
    (hMesh : Real.log r / Real.log (x : ℝ) ≤ 1 / 8) :
    let a : ℝ := 5 / 4
    let b : ℝ := 132301 / 100000
    let δ := Real.log r / Real.log (x : ℝ)
    absPrimeSum w x (fun p => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b) ≤
      ∑ j ∈ tailModulusCoverIndices a b δ,
        ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ z ≤ p),
          abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
  intro a b δ
  classical
  let keep := fun (p : ℕ) => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b
  let P := LpfBaselineRootPhases.primeModuli x keep
  let J := tailModulusCoverIndices a b δ
  let W (p : ℕ) := w.val (x : ℝ) p * Real.log (p : ℝ)
  have hP_iff (p : ℕ) : p ∈ P ↔ p ∈ Finset.Ioc x ((2 * x) ^ 2 + 1) ∧ p.Prime ∧ keep p := by
    unfold P LpfBaselineRootPhases.primeModuli
    simp only [Finset.mem_filter]
  have hx₀ : 0 < x := Nat.zero_lt_one.trans hx
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hPart (p : ℕ) (hp : p ∈ P) :
      W p = ∑ j ∈ J, abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
    have hpA : keep p := ((hP_iff p).mp hp).2.2
    have hCover := tail_modulus_windows_cover hxR hr (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by norm_num : (5 / 4 : ℝ) ≤ 132301 / 100000) (by linarith only [hMesh]) hpA.1.le hpA.2
    change (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) = 1 at hCover
    calc
      _ = (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) * W p := by
        rw [hCover, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold W abs_observedTailPrimeWeight; ring
  change (∑ p ∈ P, W p) ≤ _
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hPart
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      let Q := Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊
      let f := abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j)
      have hPpos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
      have hPnonneg (p : ℕ) : 0 ≤ f p :=
        abs_observed_tail_prime_weight_nonneg w trivial hx₀ trivial hr (r ^ j) p
      have hSum : (∑ p ∈ P, f p) = ∑ p ∈ P.filter (fun p => p ∈ Q), f p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro p hp hn
        exact abs_observed_tail_prime_weight_zero_outside w (x : ℝ) hPpos hr hr₂
          (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
      rw [hSum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hPnonneg p)
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpPrime, _⟩ := (hP_iff p).mp hpP
      exact Finset.mem_filter.mpr ⟨hpQ, hpPrime, hz.trans ((Finset.mem_Ioc.mp hpI).1.le)⟩

def abs_tailWindowTypeIDiscrepancy (w : AbsCountFamily) (x r P Xb : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 (z ^ 2), |∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun n => d ∣ n),
    LpfBaselineRootPhases.smoothModulusWeight r ((n : ℝ) / P) * Real.log (n : ℝ) *
      (w.val x n - Xb * (rho n : ℝ) / n)|


theorem abs_tail_observed_window_sieve_bound {r ε η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop,
      ∀ (w : AbsCountFamily) (hw : True)
        (hSupport : True)
        {x : ℕ} (hx : 0 < x) (P Xb E : ℝ), 1 ≤ P → ((z ^ 2 : ℕ) : ℝ) ≤ P →
        0 ≤ Xb → abs_tailWindowTypeIDiscrepancy w (x : ℝ) r P Xb z ≤ E →
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun p => p.Prime ∧ z ≤ p),
            abs_observedTailPrimeWeight w (x : ℝ) r P p ≤
          Xb * (∫ t in (1 : ℝ)..r ^ 2,
            (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (P * t)) *
            (1 + ε) / Real.log (z : ℝ) + E +
          C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * ((z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + η) := by
  obtain ⟨C₁, hC₁, hSieve⟩ := upper_dyadic_prime_window hε hη
  obtain ⟨C₂, hC₂, hWeight⟩ := LpfBaselineRootPhases.modulus_log_density_sieve_weight hr hr₂
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, hSieve.mono fun z hZ w hw hSupport x hx P Xb E hP hL hXb hType => ?_⟩
  obtain ⟨g, hψ₁, hψ₂, hψ₀, hG, hD, hGrad, hInt⟩ := hWeight P hP
  let ψ := LpfBaselineRootPhases.modulusLogDensity r P
  let B := C₂ * (1 + Real.log P)
  let O := abs_observedTailPrimeWeight w (x : ℝ) r P
  let a (n : ℕ) := Xb * (P⁻¹ * ψ ((n : ℝ) / P) * (rho n : ℝ))
  let I := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  have hDifference : (∑ d ∈ Finset.Ioc 0 (z ^ 2), |∑ n ∈ I.filter (fun n => d ∣ n), (O n - a n)|) =
      abs_tailWindowTypeIDiscrepancy w (x : ℝ) r P Xb z := by
    unfold abs_tailWindowTypeIDiscrepancy
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg abs
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : 0 < n := Nat.zero_lt_of_lt ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1)
    exact abs_tail_window_real_sieve_difference w (x : ℝ) r P Xb (zero_lt_one.trans_le hP) hn₀
  have hB : 0 ≤ B := mul_nonneg hC₂.le (by linarith only [Real.log_nonneg hP])
  have hMain := hZ P hL O ψ g B Xb (abs_observed_tail_prime_weight_nonneg w hw hx hSupport hr P)
    hXb hB hψ₁ hψ₂ hψ₀ hG hD hGrad E (hDifference.trans_le hType)
  rw [show (∫ t in (1 : ℝ)..2, ψ t) = ∫ t in (1 : ℝ)..r ^ 2, ψ t from hInt] at hMain
  refine hMain.trans_eq ?_
  unfold B ψ LpfBaselineRootPhases.modulusLogDensity
  ring


theorem abs_tail_prime_mass_of_uniform_typeI (w : AbsCountFamily)
    (hw : True)
    (hSupport : True)
    (hI : 0 < w.mass) {r ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hη : 0 < η)
    (e : ℝ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hType : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (132301 / 100000 : ℝ) →
      abs_tailWindowTypeIDiscrepancy w (x : ℝ) r P (w.mass * x)
        ⌊(x : ℝ) ^ ((1 / 2 - ν) / 2)⌋₊ ≤ (x : ℝ) * e x) :
    ∀ᶠ x : ℕ in atTop,
      absPrimeSum w x
        (fun p => (x : ℝ) ^ (5 / 4 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (132301 / 100000 : ℝ)) ≤
      (2 * ((132301 / 100000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * ν + η) *
        (w.mass * (x : ℝ) * Real.log (x : ℝ)) := by
  let a : ℝ := 5 / 4
  let b : ℝ := 132301 / 100000
  let β : ℝ := (1 / 2 - ν) / 2
  let I := w.mass
  let z (x : ℝ) := ⌊x ^ β⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let K := (b - a + 3) / Real.log r
  have hK : 0 < K := div_pos (by norm_num [a, b]) (Real.log_pos hr)
  have ha : 0 ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hb : 0 ≤ b := by norm_num [b]
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hzT : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hβ)
  have hδ : Tendsto δ atTop (nhds 0) := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  obtain ⟨C, hC, hWin⟩ := abs_tail_observed_window_sieve_bound hr hr₂ hν (show (0 : ℝ) < 1 / 32 by norm_num)
  let err (x : ℝ) := |e x| + (C * I) * ((1 + b * Real.log x) * x ^ (-7 / 64 : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    simpa only [abs_zero, mul_zero, add_zero] using
      he.abs.add ((tendsto_tail_model_error_factor b).const_mul (C * I))
  have hErrSmall : ∀ᶠ x : ℝ in atTop, err x < η * I / K := herr.eventually_lt_const
    (div_pos (mul_pos hη hI) hK)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hc.eventually (hδ.eventually_lt_const
    (show (0 : ℝ) < 1 / 8 by norm_num)), hc.eventually (hzT.eventually_ge_atTop 2),
    hc.eventually (hzT.eventually hWin), hType, hc.eventually hErrSmall,
    hc.eventually (tail_sieve_coefficient_eventually_upper hr hν hν' hν.le le_rfl)]
    with x hx hδSmall hz₀ hW hT hE hCoefficient
  let X : ℝ := x
  let Xb := I * X
  let Z := z X
  let J := tailModulusCoverIndices a b (δ X)
  let U (j : ℕ) := ∫ t in (1 : ℝ)..r ^ 2,
    (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (r ^ j * t)
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hx₀ : 0 < X := zero_lt_one.trans hxR
  have hLog := Real.log_pos hxR
  have hTwoZ : 2 ≤ Z := hz₀
  have hLogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hZBound := tail_sieve_level_bounds hxR.le hν.le hν'
  have hzLE : Z ≤ x := by
    have hZ' : (Z : ℝ) ≤ (x : ℝ) := hZBound.1
    exact_mod_cast hZ'
  have hzSq : ((Z ^ 2 : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := hZBound.2
  have hδx : 0 < δ X := div_pos (Real.log_pos hr) hLog
  have hCard0 : (J.card : ℝ) * δ X ≤ b - a + 3 :=
    tail_modulus_cover_card_le ha hab hδx
      (hδSmall.le.trans (by norm_num [a])) (hδSmall.le.trans (by norm_num))
  have hCard : (J.card : ℝ) ≤ K * Real.log X := by
    rw [show K * Real.log X = (b - a + 3) / δ X by
      unfold δ K
      field_simp [hLog.ne', (Real.log_pos hr).ne'] <;> ring]
    exact (le_div_iff₀ hδx).mpr hCard0
  have hWindow (j : ℕ) (hj : j ∈ J) :
      (∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        abs_observedTailPrimeWeight w X r (r ^ j) p) ≤
      Xb * U j * (1 + ν) / Real.log (Z : ℝ) + X * err X := by
    let P := r ^ j
    have hP := tail_modulus_window_scale_bounds hxR hr hδSmall.le hj
    have hCut : ((Z ^ 2 : ℕ) : ℝ) ≤ P := hzSq.trans ((by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hxR.le (by norm_num : (1 / 2 : ℝ) ≤ 1))
      : X ^ (1 / 2 : ℝ) ≤ X).trans hP.1)
    have h₁ := hW w trivial hSupport (Nat.zero_lt_one.trans hx) P Xb (X * e X)
      (hxR.le.trans hP.1) hCut hXb (hT P hP.1 hP.2)
    have hLogP : Real.log P ≤ b * Real.log X := by
      have h := Real.log_le_log (hx₀.trans_le hP.1) hP.2
      rwa [Real.log_rpow hx₀] at h
    have hLogP₀ : 0 ≤ 1 + Real.log P := by
      linarith only [Real.log_nonneg (hxR.le.trans hP.1)]
    have hPow := tail_model_error_power_bound hxR.le hP.1 hzSq
    have hModel : C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) *
        ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
        X * ((C * I) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ))) := by
      have hLogMajor : 1 + Real.log P ≤ 1 + b * Real.log X := by linarith only [hLogP]
      have hQ := mul_le_mul hLogMajor hPow
        (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le (hxR.le.trans hP.1)).le _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (by linarith only [mul_nonneg hb hLog.le] : 0 ≤ 1 + b * Real.log X)
      calc
        _ = (C * Xb) * ((1 + Real.log P) * (P ^ (-1 / 4 : ℝ) *
            ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ))) := by ring
        _ ≤ (C * Xb) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC.le hXb)
        _ = _ := by unfold Xb; ring
    have hE₁ : X * e X ≤ X * |e X| := mul_le_mul_of_nonneg_left (le_abs_self _) hx₀.le
    refine h₁.trans ?_
    change Xb * U j * (1 + ν) / Real.log ↑Z + X * e X + _ ≤
      Xb * U j * (1 + ν) / Real.log ↑Z + X * err X
    unfold err
    rw [mul_add]
    linarith only [hModel, hE₁]
  have hMain : (∑ j ∈ J, Xb * U j * (1 + ν) / Real.log (Z : ℝ)) ≤
      (2 * (b ^ 2 - a ^ 2) + 3 * ν) * (Xb * Real.log X) := by
    have hIdentity : (∑ j ∈ J, Xb * U j * (1 + ν) / Real.log (Z : ℝ)) =
        (((1 + ν) / (Real.log (Z : ℝ) / Real.log X)) * (∑ j ∈ J, U j / Real.log X ^ 2)) *
          (Xb * Real.log X) := by
      have hLogX : Real.log X ≠ 0 := hLog.ne'
      simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp [hLogX, hLogZ.ne'] <;> ring_nf <;>
        rw [mul_assoc, mul_inv_cancel₀ hLogX, mul_one]
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hCoefficient (mul_nonneg hXb hLog.le)
  have hErr₀ : 0 ≤ err X := add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC.le hI.le)
      (mul_nonneg (by linarith only [mul_nonneg hb hLog.le]) (Real.rpow_nonneg hx₀.le _)))
  have hErrSum : (J.card : ℝ) * (X * err X) ≤ η * (Xb * Real.log X) := by
    calc
      _ ≤ (K * Real.log X) * (X * err X) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hx₀.le hErr₀)
      _ ≤ (K * Real.log X) * (X * (η * I / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE.le hx₀.le) (mul_nonneg hK.le hLog.le)
      _ = _ := by unfold Xb; field_simp [hK.ne'] <;> ring
  calc
    _ ≤ ∑ j ∈ J, ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        abs_observedTailPrimeWeight w X r (r ^ j) p := abs_tail_prime_mass_le_smooth_windows w hw hx hSupport hr hr₂ hzLE hδSmall.le
    _ ≤ ∑ j ∈ J, (Xb * U j * (1 + ν) / Real.log (Z : ℝ) + X * err X) :=
      Finset.sum_le_sum hWindow
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul]
      exact add_le_add hMain hErrSum


theorem abs_f_six_actual_window_of_source_typeII {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (w : AbsCountFamily) {x α l u ν Xb C E : ℝ}
      (hx : 1 < x) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
      (hStep : Real.log 2 ≤ ν / 4 * Real.log x)
      (hα : 7 / 6 ≤ α) (hl : α - 1 + 3 * ν ≤ l) (hu : u ≤ (2 - α) / 3 - 2 * ν)
      (hC : 0 ≤ C) (hE : 0 ≤ E) (hX : (⌊2 * x ^ α⌋₊ : ℝ) ≤ x ^ C)
      (hpBound : ∀ p ∈ (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime, ((p + 1 : ℕ) : ℝ) ≤ x ^ C)
      (hType : abs_SixthBranchTypeII w x Xb ν E),
      let P := x ^ α
      |sixthObservedStrictWindow x α l u
        (fun n => fsixWindowWeight r P n * w.val x n) -
        Xb * sixthRootModelStrictWindow r x α l u| ≤
          (8 * ((C + 1) * Real.log x + Real.log 4) + 4) *
            (Real.exp C * ((2 : ℝ) * (Nat.log 2 ⌊2 * P⌋₊ + 1 : ℕ) *
              (A * (1 + |Real.log P|) * E))) := by
  let ψ (t : ℝ) : ℂ := LpfBaselineRootPhases.smoothModulusWeight r t
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp
    (LpfBaselineRootPhases.smoothModulusWeight_properties hr).1
  have hs : Function.support ψ ⊆ Set.Icc (1 : ℝ) 2 := by
    intro t ht
    have ht' := not_not.mp fun h => ht (by
      simpa only [ψ, Complex.ofReal_zero] using congrArg Complex.ofReal
        ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.2 t h))
    exact ⟨ht'.1.le, ht'.2.le.trans hr₂⟩
  obtain ⟨A, hA, hLog⟩ := LpfBaselineRootPhases.norm_log_smoothed_modulus_bilinear_le ψ hψ zero_lt_one hs
  refine ⟨A, hA, ?_⟩
  intro w x α l u ν Xb C E hx hν hν' hStep hα hl hu hC hE hX hpBound hType P
  have hP : 0 < P := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  let X := ⌊2 * P⌋₊
  let S := (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime
  let R := (squarefreeMobiusFactors X).image (fun s => s.1 * s.2)
  let W (k : ℕ) : ℂ := abs_fsixWindowDiscrepancy w x r P Xb k
  let E₀ := A * (1 + |Real.log P|) * E
  have hE₀ : 0 ≤ E₀ := mul_nonneg (mul_nonneg hA.le (by positivity)) hE
  refine abs_f_six_actual_strict_window_typeII w hx hr hr₂ hC hX hpBound ?_
  intro supportWeight supportPrimes supportCofactors a b ha hb
  have hS (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ X := by
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have huα : u ≤ α := by linarith only [hu, hα, hν]
    have hp' : (p : ℝ) ≤ x ^ u := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) u)).mp
      (Finset.mem_Ioc.mp hpI).2
    refine ⟨hpP.pos, Nat.le_floor ?_⟩
    exact (hp'.trans (Real.rpow_le_rpow_of_exponent_le hx.le huα)).trans (by linarith only [hP])
  have hW (k : ℕ) (hk : W k ≠ 0) : P < (k : ℝ) ∧ (k : ℝ) ≤ 2 * P := by
    have h := abs_fsix_window_discrepancy_support w x Xb hr hP (show abs_fsixWindowDiscrepancy w x r P Xb k ≠ 0 from
      fun h => hk (by simp [W, h]))
    exact ⟨h.1, h.2.le.trans (mul_le_mul_of_nonneg_right hr₂ hP.le)⟩
  change ‖∑ m ∈ R, ∑ p ∈ S, a m * b p * W (p * m)‖ ≤ (2 : ℝ) * (Nat.log 2 X + 1 : ℕ) * E₀
  have hComm : (∑ m ∈ R, ∑ p ∈ S, a m * b p * W (p * m)) =
      ∑ m ∈ R, ∑ p ∈ S, a m * b p * W (m * p) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Nat.mul_comm]
  rw [hComm]
  refine norm_bilinear_window_of_dyadic_bounds R S hP hE₀ hS a b W hW ?_
  intro j hj Q M y hy
  let N : ℝ := 2 ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let T := R.filter (fun (m : ℕ) => y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * y)
  by_cases hQ₀ : Q.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hQ₀
    have hpS : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hpS
    have hL : x ^ l < (p₀ : ℝ) := (Nat.floor_lt (Real.rpow_nonneg (by linarith) l)).mp (Finset.mem_Ioc.mp hpI).1
    have hU : (p₀ : ℝ) ≤ x ^ u := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) u)).mp (Finset.mem_Ioc.mp hpI).2
    have hWithin (p : ℕ) (hp : p ∈ Q) : N ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * N :=
      dyadic_prime_cell_range hp (hS p (Finset.mem_filter.mp hp).1).1
    have hy' : y = P / (2 * N) ∨ y = P / N := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · right
        change y = 2 * (P / (2 * N)) at hy
        rw [hy]
        field_simp [hN₀.ne'] <;> ring
    obtain ⟨hα', hyN, hβ, hβ'⟩ := fsix_dyadic_typeII_exponents hx hν hν' hStep hα hl hu
      (show P = x ^ α from rfl) hN₀ hL hU (hWithin p₀ hp₀).1 (hWithin p₀ hp₀).2 hy'
    have hx₀ := zero_lt_one.trans hx
    have hBig : (2 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
      apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hx₀ _)).mp
      rw [Real.log_rpow hx₀]
      exact hStep.trans (mul_le_mul_of_nonneg_right (by linarith only [hν']) (Real.log_pos hx).le)
    have h₄ : (4 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hBig 2
      rwa [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, show (1 / 12 : ℝ) * 2 = 1 / 6 by norm_num,
        show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at h
    have hProd' : 4 * x ≤ P := calc
      _ ≤ x ^ (1 / 6 : ℝ) * x := mul_le_mul_of_nonneg_right h₄ hx₀.le
      _ = x ^ (7 / 6 : ℝ) := by
        rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.rpow_add hx₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le hα
    have hHalf : P / 2 ≤ y * N := by
      rcases hy' with h | h
      · rw [h, show P / (2 * N) * N = P / 2 by field_simp [hN₀.ne']]
      · rw [h,div_mul_cancel₀ _ hN₀.ne']
        linarith only [hP]
    have hProd : 2 * x ≤ y * N := (by linarith only [hProd'] : 2 * x ≤ P / 2).trans hHalf
    have hM (m : ℕ) (hm : m ∈ T) : 0 < m := by
      have hm' : 0 < (m : ℝ) := lt_trans (lt_of_lt_of_le hN₀ hyN) (Finset.mem_filter.mp hm).2.1
      exact_mod_cast hm'
    have hQN (p : ℕ) (hp : p ∈ Q) : 0 < p := (hS p (Finset.mem_filter.mp hp).1).1
    have hRaw (c d : ℕ → ℂ) (hc : ∀ m ∈ T, ‖c m‖ ≤ (m.divisors.card : ℝ))
        (hd : ∀ p ∈ Q, ‖d p‖ ≤ 1) :
        ‖∑ m ∈ T, ∑ p ∈ Q, c m * d p * (abs_realRootWindowError w x Xb (m * p) : ℂ)‖ ≤ E :=
      hType y N hN hyN hProd hα' hβ hβ' T Q
        (fun _ hm => (Finset.mem_filter.mp hm).2) hWithin c d hc hd
        (fun p hp _ => ((Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).2).squarefree)
    have h := hLog T Q (fun m => (m.divisors.card : ℝ)) (fun _ => 1) hM hQN
      (fun m p => (abs_realRootWindowError w x Xb (m * p) : ℂ)) P E hP hE hRaw a b
      (fun m hm => ha m (Finset.mem_filter.mp hm).1) (fun p hp => hb p (Finset.mem_filter.mp hp).1)
    change ‖∑ m ∈ T, ∑ p ∈ Q, a m * b p * W (m * p)‖ ≤ E₀
    have hEq : (∑ m ∈ T, ∑ p ∈ Q, a m * b p * W (m * p)) =
        ∑ m ∈ T, ∑ p ∈ Q, a m * b p * (abs_realRootWindowError w x Xb (m * p) : ℂ) *
          ψ (((m : ℝ) * p) / P) * (Real.log ((m : ℝ) * p) : ℂ) := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      change a m * b p * ((abs_fsixWindowDiscrepancy w x r P Xb (m * p) : ℝ) : ℂ) = _
      unfold abs_fsixWindowDiscrepancy fsixWindowWeight abs_realRootWindowError ψ
      push_cast
      ring
    rw [hEq]
    exact h
  · have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ₀
    rw [he]
    simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact hE₀


theorem abs_f_six_actual_window_eventually_lower_of_source_typeII (w : AbsCountFamily)
    (hw : True)
    (hI : 0 < w.mass) {r ν ε d : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (hε : 0 < ε) (hε' : ε ≤ 5607 / 10000) (hd : 0 < d)
    (hType : ∀ᶠ x : ℝ in atTop,
      abs_SixthBranchTypeII w x (w.mass * x) ν (x ^ (1 - d))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ α ∈ Set.Icc (7 / 6 : ℝ) (5 / 4),
      ∀ l u : ℝ, α - 1 + 3 * ν ≤ l → l ≤ u → u ≤ (2 - α) / 3 - 2 * ν →
      let P := x ^ α
      let Xb := w.mass * x
      let a := fun n => fsixWindowWeight r P n * w.val x n
      Xb * ((((5607 : ℝ) / 10000 - ε) * Real.log r) * (α * (1 / l - 1 / u)) -
        C / Real.log x) - x ^ (1 - d / 2) ≤
        ∑ p ∈ (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime, weightedRoughSum a ⌊2 * P⌋₊ p p := by
  obtain ⟨A, hA, hWin⟩ := abs_f_six_actual_window_of_source_typeII hr hr₂
  obtain ⟨C, hC, hModel⟩ := f_six_geometric_window_transfer hr hr₂ hε hε'
  have hStep : ∀ᶠ x : ℝ in atTop, Real.log 2 ≤ ν / 4 * Real.log x := by
    have h := (Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < ν / 4)).eventually_ge_atTop
      (Real.log 2)
    exact h
  have hLoss := f_six_dyadic_perron_loss_eventually (by norm_num : (0 : ℝ) ≤ 4) hA hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hStep, hLoss, hModel, hType]
    with x hx hδ hLossx hModelx hTy
  intro α hα l u hl hlu hu P Xb a
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hx₀ := zero_lt_one.trans hx₁
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hWeight (n : ℕ) : 0 ≤ fsixWindowWeight r P n := by
    have hψ := (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.1 ((n : ℝ) / P)
    have hLog : 0 ≤ Real.log (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp
      · exact Real.log_nonneg (by exact_mod_cast h)
    exact mul_nonneg hψ.1 hLog
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (hWeight n) (w.nonneg x n)
  have hu' : u ≤ (2 - α) / 3 := by linarith only [hu, hν]
  obtain ⟨hX, hp⟩ := fsix_window_size_le_fourth_power hx hα.2 hu' hα.1
  have hWin' := hWin w hx₁ hν.le hν' hδ hα.1 hl hu (by norm_num : (0 : ℝ) ≤ 4)
    (Real.rpow_nonneg hx₀.le (1 - d)) hX (hp l) hTy
  have hErr := hWin'.trans (hLossx α hα ⌊2 * P⌋₊ hX)
  exact hModelx α hα l u (by linarith only [hl, hν]) hlu hu' a Xb _ ha hXb hErr


theorem abs_observed_tail_prime_weight_vanishes_on_density_zero (w : AbsCountFamily)
    {x : ℕ} (_hx : 0 < x) (_hS : True) (r P : ℝ)
    {u p : ℕ} (hp : p.Prime) (hd : p ∣ u) (hZero : rootSievePrimeDensity p = 0) :
    abs_observedTailPrimeWeight w (x : ℝ) r P u = 0 := by
  unfold abs_observedTailPrimeWeight
  rw [w.vanish (x : ℝ) u p hp hd hZero, mul_zero]

theorem abs_observed_prefixed_sifted_sum_eq (w : AbsCountFamily) {x : ℕ} (hx : 0 < x)
    (hn : True) (hS : True)
    {r : ℝ} (hr : 1 < r) (P mass : ℝ) (X u z : ℕ) :
    let A := abs_observedTailPrimeWeight w (x : ℝ) r P
    let ha : ∀ n, 0 ≤ A (u * n) := fun n => abs_observed_tail_prime_weight_nonneg w hn hx hS hr P (u * n)
    (quadraticRootSieveWithWeights (Finset.Ioc 0 (X / u)) (fun n => A (u * n)) ha mass z).siftedSum =
      weightedRoughSum A X u z := by
  intro A ha
  apply quadraticWeightedSieve_eq_weightedRoughSum A X u z ha mass
  intro p n hp hd hZero
  exact abs_observed_tail_prime_weight_vanishes_on_density_zero w hx hS r P hp
    (hd.trans (dvd_mul_left n u)) hZero


set_option maxHeartbeats 1500000 in
theorem abs_observed_prefixed_rosser_lower_at_ratio {s ε : ℝ} (hs : 2 ≤ s) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ (w : AbsCountFamily) (hw : True)
      (hSupport : True) {x : ℕ} (hx : 0 < x) {r : ℝ} (hr : 1 < r)
      (P mass : ℝ) (hMass : 0 ≤ mass) (X u : ℕ),
      let A := abs_observedTailPrimeWeight w (x : ℝ) r P
      let hA : ∀ n, 0 ≤ A n := abs_observed_tail_prime_weight_nonneg w hw hx hSupport hr P
      let S := prefixedRootSieve A hA mass X u z
      let D := ⌊(z : ℝ) ^ s⌋₊
      let weight := LinearSieve.lowerRosserWeight S.prodPrimes D
      mass * rootSieveDensity u * ((rationalSieveLowerEnvelope s - ε) / (rootModelConstant * Real.log (z : ℝ))) +
        signedSieveRemainder S D weight ≤ weightedRoughSum A X u z := by
  filter_upwards [quadratic_sieve_absolute_lower hs hε, eventually_ge_atTop (2 : ℕ)] with z hMain hz
  intro w hw hSupport x hx r hr P mass hMass X u A hA S D weight
  have hfac : S.prodPrimes.primeFactors = rootSieveSupportedPrimes z := quadraticRootSieve_primeFactors 0 z
  have hLevel : z ≤ D := floor_level_ge_cutoff (by omega) (by linarith only [hs])
  have hcut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < D := by
    rw [hfac] at hp
    exact ((mem_rootSieveSupportedPrimes.mp hp).1).trans_le hLevel
  have hcert := LinearSieve.lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero hcut
  have hfinite := LinearSieve.sum_of_lowerMoebiusOn_le_siftedSum (S := S) weight hcert
  rw [sieve_sum_eq_main_and_signed_remainder S D weight
    (LinearSieve.lowerRosserWeight_hasLowerLevelSupport S.prodPrimes D)] at hfinite
  have hEq : S.siftedSum = weightedRoughSum A X u z :=
    abs_observed_prefixed_sifted_sum_eq w hx hw hSupport hr P (mass * rootSieveDensity u) X u z
  have hDen : 0 < rootModelConstant * Real.log (z : ℝ) :=
    mul_pos rootModelConstant_pos (Real.log_pos (by exact_mod_cast (show 1 < z by omega)))
  have hMainEq : S.mainSum weight =
      (quadraticRootSieve 0 z).mainSum
        (LinearSieve.lowerRosserWeight (quadraticRootSieve 0 z).prodPrimes D) := rfl
  have hC : (rationalSieveLowerEnvelope s - ε) / (rootModelConstant * Real.log (z : ℝ)) ≤ S.mainSum weight := by
    apply (div_le_iff₀ hDen).2
    rw [hMainEq, mul_comm]
    exact hMain
  have hm : 0 ≤ mass * rootSieveDensity u := mul_nonneg hMass (root_sieve_density_nonnegative u)
  change mass * rootSieveDensity u * S.mainSum weight + signedSieveRemainder S D weight ≤ S.siftedSum at hfinite
  exact (add_le_add (mul_le_mul_of_nonneg_left hC hm) le_rfl).trans (hfinite.trans_eq hEq)


set_option maxHeartbeats 1500000 in
theorem abs_observed_prefixed_rosser_upper_at_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 3 → ∀ (w : AbsCountFamily) (hw : True)
      (hSupport : True) {x : ℕ} (hx : 0 < x) {r : ℝ} (hr : 1 < r)
      (P mass : ℝ) (hMass : 0 ≤ mass) (X u : ℕ),
      let A := abs_observedTailPrimeWeight w (x : ℝ) r P
      let hA : ∀ n, 0 ≤ A n := abs_observed_tail_prime_weight_nonneg w hw hx hSupport hr P
      let S := prefixedRootSieve A hA mass X u z
      let D := ⌊(z : ℝ) ^ s⌋₊
      let weight := LinearSieve.upperRosserWeight S.prodPrimes D
      weightedRoughSum A X u z ≤
        mass * rootSieveDensity u * ((2 / s + ε) / (rootModelConstant * Real.log (z : ℝ))) +
          signedSieveRemainder S D weight := by
  filter_upwards [quadratic_sieve_absolute_upper hε, eventually_ge_atTop (2 : ℕ)] with z hMain hz
  intro s hs hs' w hw hSupport x hx r hr P mass hMass X u A hA S D weight
  have hfac : S.prodPrimes.primeFactors = rootSieveSupportedPrimes z := quadraticRootSieve_primeFactors 0 z
  have hLevel := floor_level_ge_cutoff (show 1 ≤ z by omega) (show 1 ≤ s by linarith only [hs])
  have hcut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < D := by
    rw [hfac] at hp
    exact ((mem_rootSieveSupportedPrimes.mp hp).1).trans_le hLevel
  have hcert := LinearSieve.upperRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero
    (show 1 < D from (show 1 < z by omega).trans_le hLevel) hcut
  have hfinite := LinearSieve.siftedSum_le_sum_of_upperMoebiusOn (S := S) weight hcert
  rw [sieve_sum_eq_main_and_signed_remainder S D weight
    (LinearSieve.upperRosserWeight_hasUpperLevelSupport S.prodPrimes D)] at hfinite
  have hEq : S.siftedSum = weightedRoughSum A X u z :=
    abs_observed_prefixed_sifted_sum_eq w hx hw hSupport hr P (mass * rootSieveDensity u) X u z
  have hMainEq : S.mainSum weight =
      (quadraticRootSieve 0 z).mainSum (LinearSieve.upperRosserWeight (quadraticRootSieve 0 z).prodPrimes D) := rfl
  have hs₀ : 0 < s := by linarith only [hs]
  have hmax : max (2 / s) (2 / 3) = 2 / s :=
    max_eq_left (div_le_div_of_nonneg_left (by norm_num) hs₀ hs')
  have hDen : 0 < rootModelConstant * Real.log (z : ℝ) :=
    mul_pos rootModelConstant_pos (Real.log_pos (by exact_mod_cast (show 1 < z by omega)))
  have hC : S.mainSum weight ≤ (2 / s + ε) / (rootModelConstant * Real.log (z : ℝ)) := by
    apply (le_div_iff₀ hDen).2
    rw [hMainEq, mul_comm,← hmax]
    exact hMain s hs (hs'.trans (by norm_num))
  have hm := mul_nonneg hMass (root_sieve_density_nonnegative u)
  calc
    _ = S.siftedSum := hEq.symm
    _ ≤ mass * rootSieveDensity u * S.mainSum weight + signedSieveRemainder S D weight := hfinite
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hC hm) le_rfl


set_option maxHeartbeats 2200000 in
theorem abs_prefixed_rosser_smooth_remainder {r ε η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : AbsCountFamily) (hw : True)
      (hSupport : True) {x : ℕ} (hx : 0 < x)
      (P Xb : ℝ) (hP : 1 ≤ P) (hXb : 0 ≤ Xb)
      (L : ℕ) (hL : 1 ≤ L) (hLP : (L : ℝ) ≤ P)
      (U : Finset ℕ) (z D : ℕ → ℕ) (weights : ℕ → ℕ → ℝ),
      (∀ u ∈ U, Squarefree u ∧ u * D u ≤ L ∧ ∀ p ∈ u.primeFactors, z u ≤ p) →
      (∀ u ∈ U, ∀ d, |weights u d| ≤ 1) →
      let A := abs_observedTailPrimeWeight w (x : ℝ) r P
      let m := tailSieveMainMass r P Xb
      let S (u : ℕ) := prefixedRootSieve A
        (abs_observed_tail_prime_weight_nonneg w hw hx hSupport hr P) m ⌊2 * P⌋₊ u (z u)
      |∑ u ∈ U, signedSieveRemainder (S u) (D u) (weights u)| ≤
        C * (L : ℝ) ^ ε * (abs_smoothRootTypeIDiscrepancy w (x : ℝ) r P Xb L +
          Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 + η)) := by
  obtain ⟨K,hK,hErr⟩ := prefixed_rough_rosser_remainders hε
  obtain ⟨K₁,hK₁,hModel⟩ := summed_dyadic_root_model_error hη
  obtain ⟨K₂,hK₂,hWeight⟩ := LpfBaselineRootPhases.modulus_log_density_sieve_weight hr hr₂
  let C := K * max 1 (K₁ * K₂)
  refine ⟨C,mul_pos hK (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro w hw hSupport x hx P Xb hP hXb L hL hLP U z D weights hU hCoeff A m S
  let ψ := LpfBaselineRootPhases.modulusLogDensity r P
  let B := tailRootModelWeight r P Xb
  let T := (Finset.Ioc 0 L).filter Squarefree
  let E := abs_smoothRootTypeIDiscrepancy w (x : ℝ) r P Xb L
  let F := Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 + η)
  have hA : ∀ n, 0 ≤ A n := abs_observed_tail_prime_weight_nonneg w hw hx hSupport hr P
  have hP₀ := zero_lt_one.trans_le hP
  have hOutB (n : ℕ) (hn : n ∉ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊) : B n = 0 :=
    tail_root_model_weight_zero_outside hr hr₂ hP₀ Xb hn
  have hType : (∑ d ∈ Finset.Ioc 0 L,
      |∑ n ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter (fun n => d ∣ n), (A n - B n)|) = E := by
    unfold E abs_smoothRootTypeIDiscrepancy
    refine Finset.sum_congr rfl fun d _ => congrArg abs ?_
    rw [tail_modulus_support_sum_eq (fun n => A n - B n) (fun n hn => by
      change abs_observedTailPrimeWeight w (x : ℝ) r P n - B n = 0
      rw [hOutB n hn,abs_observed_tail_prime_weight_zero_outside w (x : ℝ) hP₀ hr hr₂ hn,sub_zero])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn₀ := (Nat.zero_le ⌊P⌋₊).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    exact abs_tail_window_real_sieve_difference w (x : ℝ) r P Xb hP₀ hn₀
  obtain ⟨g,hψ₁,hψ₂,_,hG,hDψ,hGrad,_⟩ := hWeight P hP
  have hScale : 0 ≤ 1 + Real.log P := by linarith only [Real.log_nonneg hP]
  have hBound : 0 ≤ K₂ * (1 + Real.log P) := mul_nonneg hK₂.le hScale
  have hMod := hModel L P hL hLP T (Finset.filter_subset _ _) (fun d hd => (Finset.mem_filter.mp hd).2)
    ψ g _ hBound hψ₁ hψ₂ hG hDψ hGrad
  have hModelWide : (∑ d ∈ T,
      |(∑ n ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter (fun n => d ∣ n), B n) - m * rootSieveDensity d|) ≤
        (K₁ * K₂) * F := by
    have hTerm (d : ℕ) :
        |(∑ n ∈ (Finset.Ioc 0 ⌊2 * P⌋₊).filter (fun n => d ∣ n), B n) - m * rootSieveDensity d| =
          Xb * |(∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun n => d ∣ n),
            P⁻¹ * ψ ((n : ℝ) / P) * (rho n : ℝ)) -
            (rootModelConstant * rootSieveDensity d) * ∫ t in (1 : ℝ)..2, ψ t| := by
      rw [tail_modulus_support_sum_eq B hOutB]
      unfold B tailRootModelWeight
      rw [← Finset.mul_sum]
      have hM : m * rootSieveDensity d =
          Xb * ((rootModelConstant * rootSieveDensity d) * ∫ t in (1 : ℝ)..2, ψ t) := by
        unfold m tailSieveMainMass ψ
        ring
      rw [hM,← mul_sub,abs_mul,abs_of_nonneg hXb]
    simp only [hTerm,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hMod hXb).trans_eq (by unfold F; ring)
  have h := hErr U z D ⌊2 * P⌋₊ L A B hA weights m E ((K₁ * K₂) * F) hU hCoeff hType.le hModelWide
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hF : 0 ≤ F := by unfold F; positivity
  have hUpper : E + (K₁ * K₂) * F ≤ max 1 (K₁ * K₂) * (E + F) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hE (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)
  exact h.trans ((mul_le_mul_of_nonneg_left hUpper (by positivity)).trans_eq (by unfold C; ring))


theorem abs_observed_prefixed_lower_at_finite_ratios (T : Finset ℝ)
    (hT : ∀ s ∈ T, s ∈ Icc (2 : ℝ) 4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ s ∈ T, ∀ (w : AbsCountFamily) (hw : True)
      (hSupport : True) {x : ℕ} (hx : 0 < x) {r : ℝ} (hr : 1 < r)
      (P mass : ℝ) (hMass : 0 ≤ mass) (X u : ℕ),
      let A := abs_observedTailPrimeWeight w (x : ℝ) r P
      let hA : ∀ n, 0 ≤ A n := abs_observed_tail_prime_weight_nonneg w hw hx hSupport hr P
      let S := prefixedRootSieve A hA mass X u z
      let D := ⌊(z : ℝ) ^ s⌋₊
      let weight := LinearSieve.lowerRosserWeight S.prodPrimes D
      mass * rootSieveDensity u * ((rationalSieveLowerEnvelope s - ε) / (rootModelConstant * Real.log (z : ℝ))) +
        signedSieveRemainder S D weight ≤ weightedRoughSum A X u z := by
  exact (eventually_all_finset T).mpr (fun s hs => abs_observed_prefixed_rosser_lower_at_ratio (hT s hs).1 hε)


set_option maxHeartbeats 1300000 in
theorem abs_prefixed_rosser_remainders_from_typei_power (w : AbsCountFamily)
    (hw : True) (hSupport : True)
    {r d ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 2)
    (hI : 0 ≤ w.mass)
    (hType : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d)) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ x : ℕ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      let P := (x : ℝ) ^ α
      let Xb := w.mass * x
      let L := ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊
      ∀ (U : Finset ℕ) (z D : ℕ → ℕ) (a : ℕ → ℕ → ℝ),
      (∀ u ∈ U, Squarefree u ∧ u * D u ≤ L ∧ ∀ p ∈ u.primeFactors, z u ≤ p) →
      (∀ u ∈ U, ∀ d, |a u d| ≤ 1) →
      ∀ hx₀ : 0 < x,
      let A := abs_observedTailPrimeWeight w (x : ℝ) r P
      let m := tailSieveMainMass r P Xb
      let S (u : ℕ) := prefixedRootSieve A
        (abs_observed_tail_prime_weight_nonneg w hw hx₀ hSupport hr P) m ⌊2 * P⌋₊ u (z u)
      |∑ u ∈ U, signedSieveRemainder (S u) (D u) (a u)| ≤ (x : ℝ) ^ (1 - e) := by
  let e := min (d / 4) (1 / 100)
  have he : 0 < e := lt_min (div_pos hd (by norm_num)) (by norm_num)
  obtain ⟨C,hC,hRem⟩ := abs_prefixed_rosser_smooth_remainder hr hr₂ he (show (0 : ℝ) < 1 / 100 by norm_num)
  have hAbs := (prefixed_rosser_error_absorption hd hC.le hI).2
  refine ⟨e,he,?_⟩
  let hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hcast.eventually hType,hcast.eventually hAbs]
    with x hx hType hAbs
  intro α hα P Xb L U z D a hU ha hx₀ A m S
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hxR₀ := zero_lt_one.trans hxR
  have hP : (x : ℝ) ≤ P := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hxR.le hα.1
  have hP₂ : P ≤ (x : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hxR.le (hα.2.trans (by norm_num))
  have hXb : 0 ≤ Xb := mul_nonneg hI (Nat.cast_nonneg _)
  have hL : 1 ≤ L := Nat.le_floor (by simpa using Real.one_le_rpow hxR.le (sub_nonneg.mpr hν'))
  have hL₀ : (L : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hxR.le (sub_le_self _ hν))
  have hHalf : (x : ℝ) ^ (1 / 2 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hxR.le (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  have hLP : (L : ℝ) ≤ P := hL₀.trans (hHalf.trans hP)
  let E := abs_smoothRootTypeIDiscrepancy w (x : ℝ) r P Xb L
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (hRem w hw hSupport hx₀ P Xb (hxR.le.trans hP) hXb L hL hLP U z D a hU ha).trans
    (hAbs P L E hP hP₂ (Nat.cast_nonneg _) hL₀ hE (hType α hα))


theorem abs_prefixed_rosser_observed_aggregate_eventually (w : AbsCountFamily)
    (hw : True) (hSupport : True)
    {r d ν γ ε η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 2) (hγ : 0 < γ) (hε : 0 < ε) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hType : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d)) :
    ∀ᶠ x : ℕ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4), ∀ (A : ℝ) (U : Finset ℕ) (z k : ℕ → ℕ),
      (∀ u ∈ U, Squarefree u ∧ u.primeFactors.card ≤ 3 ∧ (x : ℝ) ^ γ ≤ (z u : ℝ) ∧
        0 < k u ∧ u = k u * z u ∧ (k u : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ν - A) ∧
        ∀ p ∈ u.primeFactors, z u ≤ p) →
      let P := (x : ℝ) ^ α
      let X := ⌊2 * P⌋₊
      let Xb := w.mass * x
      let W (n : ℕ) := abs_observedTailPrimeWeight w (x : ℝ) r P n / Xb
      let β (u : ℕ) := Real.log (z u : ℝ) / Real.log (x : ℝ)
      (∑ u ∈ U, (α * Real.log r / β u) * (((rho u : ℝ) / u) *
        (rationalSieveLowerEnvelope (A / β u - 1) - ε))) - η ≤
        ∑ u ∈ U, weightedRoughSum W X u (z u) := by
  let I := w.mass
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT,hNet⟩ := fixed_rosser_lower_ratio_net hδ
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (abs_observed_prefixed_lower_at_finite_ratios T hT hδ)
  obtain ⟨e,he,hRem⟩ := abs_prefixed_rosser_remainders_from_typei_power w hw hSupport hr hr₂ hd hν hν' hI.le hType
  let cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLarge : ∀ᶠ x : ℝ in atTop, max (max 2 (Z : ℝ)) (3 / ε) ≤ x ^ γ :=
    (tendsto_rpow_atTop hγ).eventually_ge_atTop _
  have hSmall : ∀ᶠ x : ℝ in atTop, x ^ (-e) ≤ η * I :=
    ((tendsto_rpow_neg_atTop he).eventually_lt_const (mul_pos hη hI)).mono (fun _ h => h.le)
  filter_upwards [eventually_gt_atTop (1 : ℕ),cast.eventually hLarge,cast.eventually hSmall,hRem]
    with x hx hLarge hSmall hRem
  intro α hA A U z k hU P X Xb W β
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hxR₀ := zero_lt_one.trans hxR
  have hα : 0 ≤ α := zero_le_one.trans hA.1
  have hXb : 0 < Xb := mul_pos hI hxR₀
  have hW (n : ℕ) : 0 ≤ abs_observedTailPrimeWeight w (x : ℝ) r P n :=
    abs_observed_tail_prime_weight_nonneg w hw hx₀ hSupport hr P n
  let L := ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊
  let W₀ := abs_observedTailPrimeWeight w (x : ℝ) r P
  let m := tailSieveMainMass r P Xb
  let S (u : ℕ) := prefixedRootSieve W₀ hW m X u (z u)
  let D (u : ℕ) (s : ℝ) := ⌊(z u : ℝ) ^ s⌋₊
  have hM := (tail_sieve_main_mass_normalization hr hr₂ hxR hα hXb.le).2
  have hPrereq (u : ℕ) (hu : u ∈ U) : Squarefree u ∧ 1 < z u ∧ 0 < k u ∧ u = k u * z u ∧
      (k u : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ν - A) ∧ ∀ p ∈ u.primeFactors, z u ≤ p := by
    obtain ⟨hU₀,_,hZ₀,hk,he,hk',hPr⟩ := hU u hu
    have hZ₂ : (2 : ℝ) ≤ z u := ((le_max_left _ _).trans ((le_max_left _ _).trans hLarge)).trans hZ₀
    have hZN : 2 ≤ z u := by exact_mod_cast hZ₂
    exact ⟨hU₀,hZN,hk,he,hk',hPr⟩
  have hDensity (u : ℕ) (hu : u ∈ U) : rootSieveDensity u ≤ (rho u : ℝ) / u ∧
      (rho u : ℝ) / u - rootSieveDensity u ≤ ((rho u : ℝ) / u) * ε := by
    obtain ⟨hU₀,hU₁,hZ₀,_,_,_,hPr⟩ := hU u hu
    have hQ := Real.rpow_pos_of_pos hxR₀ γ
    obtain ⟨h₁,h₂⟩ := root_sieve_density_reciprocal_loss hU₀ hQ
      (fun p hp => hZ₀.trans (by exact_mod_cast hPr p hp))
    have hDen : ((u.primeFactors.card : ℕ) : ℝ) / (x : ℝ) ^ γ ≤ ε := by
      apply (div_le_iff₀ hQ).mpr
      have hN := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hLarge)
      have hc : ((u.primeFactors.card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hU₁
      linarith only [hN,hc]
    exact ⟨sub_nonneg.mp h₁,h₂.trans (mul_le_mul_of_nonneg_left hDen (by positivity))⟩
  have hOne (u : ℕ) (hu : u ∈ U) (s : ℝ) (hs : s ∈ T) :
      m * rootSieveDensity u * ((rationalSieveLowerEnvelope s - δ) / (rootModelConstant * Real.log (z u : ℝ))) +
        signedSieveRemainder (S u) (D u s) (LinearSieve.lowerRosserWeight (S u).prodPrimes (D u s)) ≤
        weightedRoughSum W₀ X u (z u) := by
    have hN : (Z : ℝ) ≤ z u := ((le_max_right _ _).trans ((le_max_left _ _).trans hLarge)).trans (hU u hu).2.2.1
    exact hZ _ (by exact_mod_cast hN) s hs w hw hSupport hx₀ hr P m hM X u
  have hAll (V : Finset ℕ) (hV : V ⊆ U) (D : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ)
      (hD : ∀ u ∈ V, u * D u ≤ L) (hc : ∀ u ∈ V, ∀ d, |coeff u d| ≤ 1) :
      |∑ u ∈ V, signedSieveRemainder (S u) (D u) (coeff u)| ≤ (x : ℝ) ^ (1 - e) :=
    hRem α hA V z D coeff (fun u hu => ⟨(hPrereq u (hV hu)).1,hD u hu,(hPrereq u (hV hu)).2.2.2.2.2⟩) hc hx₀
  have hBound := prefixed_rosser_lower_aggregate hx hα hr hr₂ hXb.le hδ hε.le W₀ hW U z k hPrereq hDensity T hNet hOne hAll
  have hE : (x : ℝ) ^ (1 - e) ≤ η * Xb := by
    change (x : ℝ) ^ (1 - e) ≤ η * (I * x)
    rw [sub_eq_add_neg, add_comm (1 : ℝ), Real.rpow_add hxR₀, Real.rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSmall (by positivity)
  have hCut : 2 * δ + ε / 2 = ε := by unfold δ; ring
  simp_rw [sub_sub, hCut] at hBound
  have hMapped : (∑ u ∈ U, weightedRoughSum W X u (z u)) =
      (∑ u ∈ U, weightedRoughSum W₀ X u (z u)) / Xb := by
    simp only [W,W₀,weightedRoughSum,Finset.sum_div]
  rw [hMapped,le_div_iff₀ hXb]
  rw [sub_mul, Finset.sum_mul]
  have hSum : (∑ u ∈ U, (α * Real.log r / β u * (((rho u : ℝ) / u) *
      (rationalSieveLowerEnvelope (A / β u - 1) - ε))) * Xb) =
      ∑ u ∈ U, Xb * (α * Real.log r / β u) * (((rho u : ℝ) / u) *
        (rationalSieveLowerEnvelope (A / β u - 1) - ε)) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hSum]
  exact (sub_le_sub_left hE _).trans hBound


theorem abs_recursive_rosser_triple_window_lower (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν γ ε η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 2) (hγ : 0 < γ) (hε : 0 < ε) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hType : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d)) :
    ∀ᶠ x : ℕ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4), ∀ A : ℝ, ∀ P Q R : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) → (∀ s ∈ R, s.Prime ∧ (x : ℝ) ^ γ ≤ (s : ℝ)) →
      (∀ p ∈ P, ∀ q ∈ Q, ((p * q : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ν - A)) →
      (∀ q ∈ Q, ∀ s ∈ R, s < q) →
      let Y := (x : ℝ) ^ α
      let X := ⌊2 * Y⌋₊
      let Xb := w.mass * x
      let W (n : ℕ) := abs_observedTailPrimeWeight w (x : ℝ) r Y n / Xb
      let β (s : ℕ) := Real.log (s : ℝ) / Real.log (x : ℝ)
      let ρ (n : ℕ) := (rho n : ℝ) / n
      (α * Real.log r) * orderedPairWeightSum P Q ρ *
          (∑ s ∈ R, ρ s * (rationalSieveLowerEnvelope (A / β s - 1) - ε) / β s) - η ≤
        orderedTripleWeightSum P Q R (fun p q s => weightedRoughSum W X (p * q * s) s) := by
  have h := abs_prefixed_rosser_observed_aggregate_eventually w hw hSupport hr hr₂ hd hν hν' hγ hε hη hI hType
  filter_upwards [h] with x h
  intro α hα A P Q R hP hQ hR hK hQR Y X Xb W β ρ
  let U := (orderedTripleIndices P Q R).image orderedTriplePrefix
  obtain ⟨z,k,hMap,hBack,hSum⟩ := ordered_triple_prefix_data hP hQ (fun s hs => (hR s hs).1)
  have hU (u : ℕ) (hu : u ∈ U) : Squarefree u ∧ u.primeFactors.card ≤ 3 ∧ (x : ℝ) ^ γ ≤ (z u : ℝ) ∧
      0 < k u ∧ u = k u * z u ∧ (k u : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ν - A) ∧
      ∀ p ∈ u.primeFactors, z u ≤ p := by
    obtain ⟨p,hp,q,hq,s,hs,hS,hQp,rfl,hz,hk⟩ := hBack u hu
    obtain ⟨hSquare,hFactors,_⟩ := roots_prime_product_three (hP p hp) (hQ q hq) (hR s hs).1 hQp hS
    rw [hz,hk]
    have hC : (p * q * s).primeFactors.card ≤ 3 := by
      rw [hFactors]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    refine ⟨hSquare,hC,(hR s hs).2,Nat.mul_pos (hP p hp).pos (hQ q hq).pos,rfl,hK p hp q hq,?_⟩
    intro t ht
    rw [hFactors] at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (hS.trans hQp).le
    · exact hS.le
    · exact le_rfl
  let G (u : ℕ) := (α * Real.log r / β (z u)) * (ρ u * (rationalSieveLowerEnvelope (A / β (z u) - 1) - ε))
  let F (u : ℕ) := weightedRoughSum W X u (z u)
  have hObs : (∑ u ∈ U, G u) - η ≤ ∑ u ∈ U, F u := h α hα A U z k hU
  rw [hSum G,hSum F] at hObs
  have hRhs (p q s : ℕ) (hp : p ∈ P) (hq : q ∈ Q) (hs : s ∈ R) (hS : s < q) (hQp : q < p) :
      F (p * q * s) = weightedRoughSum W X (p * q * s) s := by
    unfold F
    rw [(hMap p hp q hq s hs hS hQp).1]
  let v (s : ℕ) := ρ s * (rationalSieveLowerEnvelope (A / β s - 1) - ε) / β s
  have hLhs (p q s : ℕ) (hp : p ∈ P) (hq : q ∈ Q) (hs : s ∈ R) (hS : s < q) (hQp : q < p) :
      G (p * q * s) = (α * Real.log r) * (ρ p * ρ q * v s) := by
    have hRoots := (roots_prime_product_three (hP p hp) (hQ q hq) (hR s hs).1 hQp hS).2.2
    have hρ : ρ (p * q * s) = ρ p * ρ q * ρ s := hRoots
    unfold G v
    rw [(hMap p hp q hq s hs hS hQp).1,hρ]
    ring
  have hG : orderedTripleWeightSum P Q R (fun p q s => G (p * q * s)) =
      (α * Real.log r) * orderedTripleWeightSum P Q R (fun p q s => ρ p * ρ q * v s) := by
    unfold orderedTripleWeightSum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro s hs
    split_ifs with hOrd
    · exact hLhs p q s hp hq hs hOrd.1 hOrd.2
    · simp only [mul_zero]
  have hF : orderedTripleWeightSum P Q R (fun p q s => F (p * q * s)) =
      orderedTripleWeightSum P Q R (fun p q s => weightedRoughSum W X (p * q * s) s) :=
    le_antisymm (ordered_triple_weight_sum_mono (fun p hp q hq s hs hS hQp => (hRhs p q s hp hq hs hS hQp).le))
      (ordered_triple_weight_sum_mono (fun p hp q hq s hs hS hQp => (hRhs p q s hp hq hs hS hQp).ge))
  rw [hG,hF,ordered_triple_factor_third ρ v hQR, ← mul_assoc] at hObs
  exact hObs


theorem abs_prefixed_rosser_observed_upper_eventually (w : AbsCountFamily)
    (hw : True) (hSupport : True)
    {r d ν b ε η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 2) (hb : 0 < b) (hε : 0 < ε) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hType : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d)) :
    ∀ᶠ x : ℕ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4), ∀ σ δ : ℝ, b ≤ σ → b ≤ δ →
      ∀ (U : Finset ℕ) (z₀ : ℕ → ℕ),
      (∀ u ∈ U, Squarefree u ∧ (u : ℝ) ≤ (x : ℝ) ^ (1 / 2 - ν - δ) ∧
        ⌊(x : ℝ) ^ σ⌋₊ ≤ z₀ u ∧ ∀ p ∈ u.primeFactors, z₀ u ≤ p) →
      let P := (x : ℝ) ^ α
      let X := ⌊2 * P⌋₊
      let Xb := w.mass * x
      let W (n : ℕ) := abs_observedTailPrimeWeight w (x : ℝ) r P n / Xb
      (∑ u ∈ U, weightedRoughSum W X u (z₀ u)) ≤
        (∑ u ∈ U, (rho u : ℝ) / u) * (α * Real.log r * max (2 / δ) (2 / (3 * σ)) + ε) + η := by
  let I := w.mass
  let b' := min b (2 * b / 3)
  have hb' : 0 < b' := lt_min hb (by positivity)
  let K := (5 / 4 : ℝ) * Real.log r
  let L := b'⁻¹
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Real.log_nonneg hr.le)
  have hL : 0 ≤ L := inv_nonneg.mpr hb'.le
  let H := K * (L + 3) + 3 * (L + 1)
  have hH : 0 ≤ H := by unfold H; positivity
  let e₀ := min 1 (ε / (H + 1))
  have he₀ : 0 < e₀ := lt_min zero_lt_one (div_pos hε (by positivity))
  have he₁ : e₀ ≤ 1 := min_le_left _ _
  have he₂ : e₀ * H ≤ ε := by
    have he := (le_div_iff₀ (show 0 < H + 1 by positivity)).mp (show e₀ ≤ ε / (H+1) from min_le_right _ _)
    linarith only [he,he₀.le]
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (abs_observed_prefixed_rosser_upper_at_ratio he₀)
  obtain ⟨e,he,hRem⟩ := abs_prefixed_rosser_remainders_from_typei_power w hw hSupport hr hr₂ hd hν hν' hI.le hType
  let cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := floor_power_log_relative_error hb' he₀ Z
  have hConst : ∀ᶠ x : ℝ in atTop, modulusLogWindowConstant r / Real.log x ≤ e₀ :=
    ((Real.tendsto_log_atTop.const_div_atTop (modulusLogWindowConstant r)).eventually_lt_const he₀).mono
      (fun _ h => h.le)
  have hSmall : ∀ᶠ x : ℝ in atTop, x ^ (-e) ≤ η * I :=
    ((tendsto_rpow_neg_atTop he).eventually_lt_const (mul_pos hη hI)).mono (fun _ h => h.le)
  filter_upwards [eventually_gt_atTop (1 : ℕ),cast.eventually hLog,cast.eventually hConst,cast.eventually hSmall,hRem]
    with x hx hLog hConst hSmall hRem
  intro α hα σ δ hσ hδ U z₀ hU P X Xb W
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hxR₀ := zero_lt_one.trans hxR
  have hα₀ : 0 ≤ α := zero_le_one.trans hα.1
  have hXb : 0 < Xb := mul_pos hI hxR₀
  let ζ := reducedRosserCutExponent σ δ
  let s := reducedRosserUpperRatio σ δ
  let z := ⌊(x : ℝ) ^ ζ⌋₊
  let D := ⌊(z : ℝ) ^ s⌋₊
  let B := ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊
  let A := abs_observedTailPrimeWeight w (x : ℝ) r P
  have hA (n : ℕ) : 0 ≤ A n := abs_observed_tail_prime_weight_nonneg w hw hx₀ hSupport hr P n
  let mass := tailSieveMainMass r P Xb
  let S (u : ℕ) := prefixedRootSieve A hA mass X u z
  let weight (u : ℕ) := LinearSieve.upperRosserWeight (S u).prodPrimes D
  have hζ₀ : b' ≤ ζ := le_min ((min_le_left _ _).trans hσ)
    ((min_le_right _ _).trans (by linarith only [hδ]))
  obtain ⟨hzZ,hz₁,_,hzL⟩ := hLog ζ hζ₀
  obtain ⟨hζ,hζσ,hs,hs₃,_,hRatio⟩ := reduced_rosser_upper_exponents (hb.trans_le hσ) (hb.trans_le hδ)
  have hMass := (tail_sieve_main_mass_normalization hr hr₂ hxR hα₀ hXb.le).2
  have hAZ : α * Real.log r ≤ K := mul_le_mul_of_nonneg_right hα.2 (Real.log_nonneg hr.le)
  have hInv : ζ⁻¹ ≤ L := (inv_le_inv₀ (hb'.trans_le hζ₀) hb').mpr hζ₀
  let G := α * Real.log r * max (2 / δ) (2 / (3 * σ)) + ε
  have hLevel (u : ℕ) (hu : u ∈ U) : z ≤ z₀ u ∧ u * D ≤ B := by
    obtain ⟨_,huB,huZ,_⟩ := hU u hu
    have h' := reduced_rosser_upper_level hxR (hb.trans_le hσ) (hb.trans_le hδ) huB
    refine ⟨h'.1.trans huZ,?_⟩
    have hN := h'.2
    rw [sub_add_cancel] at hN
    exact Nat.le_floor hN
  have hOne (u : ℕ) (hu : u ∈ U) :
      weightedRoughSum A X u (z₀ u) ≤ Xb * ((rho u : ℝ) / u) * G +
        signedSieveRemainder (S u) D (weight u) := by
    have hU₀ := (hU u hu).1
    obtain ⟨hρ,_⟩ := root_sieve_density_reciprocal_loss hU₀ (show (0 : ℝ) < 1 by norm_num)
      (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    have hOne := hZ z hzZ s hs hs₃ w hw hSupport hx₀ hr P mass hMass X u
    have hMain := prefixed_rosser_upper_main_normalized hr hr₂ hxR hα₀ hXb.le hζ hs he₀.le he₁ hAZ hInv hConst
      hz₁ hzL (sub_nonneg.mp hρ)
    rw [hRatio] at hMain
    have hCoeff : _ ≤ G := add_le_add le_rfl he₂
    have hm := hMain.trans (mul_le_mul_of_nonneg_left hCoeff (show 0 ≤ Xb * ((rho u : ℝ) / u) by positivity))
    exact (weighted_rough_sum_antitone A hA X u (hLevel u hu).1).trans
      (hOne.trans (add_le_add hm le_rfl))
  have hRemainder := hRem α hα U (fun _ => z) (fun _ => D) weight
    (fun u hu => ⟨(hU u hu).1,(hLevel u hu).2,fun p hp => (hLevel u hu).1.trans ((hU u hu).2.2.2 p hp)⟩)
    (fun u _ d => LinearSieve.abs_upperRosserWeight_le_one (S u).prodPrimes D d) hx₀
  have hE : (x : ℝ) ^ (1 - e) ≤ η * Xb := by
    change (x : ℝ) ^ (1 - e) ≤ η * (I * x)
    rw [sub_eq_add_neg,add_comm (1 : ℝ),Real.rpow_add hxR₀,Real.rpow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSmall hxR₀.le
  have hTot := Finset.sum_le_sum hOne
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at hTot
  have hNorm : (∑ u ∈ U, weightedRoughSum W X u (z₀ u)) =
      (∑ u ∈ U, weightedRoughSum A X u (z₀ u)) / Xb := by
    simp only [W,A,weightedRoughSum,Finset.sum_div]
  rw [hNorm,div_le_iff₀ hXb]
  have hR := (abs_le.mp hRemainder).2.trans hE
  linarith only [hTot,hR]


set_option maxHeartbeats 2500000 in
theorem abs_recursive_selected_products_typeii_of_power (w : AbsCountFamily) {r ν d : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hd : 0 < d)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), ∀ S T : Finset ℕ,
      (∀ m ∈ S, 0 < m) →
      (∀ n ∈ T, Squarefree n ∧ x ^ (α - 1 + 3 * ν) < (n : ℝ) ∧ (n : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν)) →
      ∀ c e : ℕ → ℂ, (∀ m ∈ S, ‖c m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
        (∀ n ∈ T, ‖e n‖ ≤ (n.divisors.card : ℝ) ^ 2) →
      ‖∑ m ∈ S, ∑ n ∈ T, c m * e n * (abs_fsixWindowDiscrepancy w x r (x ^ α)
          (w.mass * x) (m * n) : ℂ)‖ ≤ x ^ (1 - d / 4) := by
  let ψ (u : ℝ) : ℂ := LpfBaselineRootPhases.smoothModulusWeight r u
  have hψ := LpfBaselineRootPhases.smoothModulusWeight_properties hr
  have hψC : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hψ.1
  have hψS : Function.support ψ ⊆ Icc (1 : ℝ) 2 := by
    intro u hu
    have h : u ∈ Ioo (1 : ℝ) (r ^ 2) := not_not.mp fun h => hu (by simp [ψ,hψ.2.2 u h])
    exact ⟨h.1.le,h.2.le.trans hr₂⟩
  obtain ⟨C,hC,hLog⟩ := LpfBaselineRootPhases.norm_log_smoothed_modulus_bilinear_le ψ hψC zero_lt_one hψS
  have hStep := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / (ν / 4))
  have hErr := f_six_dyadic_perron_loss_eventually (C := 4) (by norm_num) hC (show 0 < d / 2 by positivity)
  filter_upwards [eventually_gt_atTop (4 : ℝ),hStep,hTypeII,selected_product_right_divisor_power hd,hErr]
    with x hx hStep hInput hDiv hErr
  intro α hα S T hS hT c e hc he
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 4).trans hx
  have hx₀ := zero_lt_one.trans hx₁
  have hLogX := Real.log_pos hx₁
  have hStep' : Real.log 2 ≤ ν / 4 * Real.log x := by
    rw [mul_comm]
    exact (div_le_iff₀ (show 0 < ν / 4 by positivity)).mp hStep
  let l := α - 1 + 3 * ν
  let u := (2 - α) / 3 - 2 * ν
  let P := x ^ α
  let X := ⌊2 * P⌋₊
  let Xb := w.mass * x
  let W (k : ℕ) : ℂ := abs_fsixWindowDiscrepancy w x r P Xb k
  let Y := x ^ (1 - d / 2)
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hX : (X : ℝ) ≤ x ^ (4 : ℝ) := calc
    _ ≤ 2 * P := Nat.floor_le (by positivity)
    _ ≤ _ := by
      have hP₂ := Real.rpow_le_rpow_of_exponent_le hx₁.le (hα.2.trans (by norm_num : (61 / 50 : ℝ) ≤ 2))
      rw [Real.rpow_two] at hP₂
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
      nlinarith only [hP₂, mul_nonneg (show 0 ≤ x ^ (2 : ℕ) - 2 by nlinarith only [hx,sq_nonneg (x-4)]) (sq_nonneg x)]
  have hT₀ (n : ℕ) (hn : n ∈ T) : 0 < n ∧ (n : ℝ) ≤ x := by
    have hd := (Real.rpow_pos_of_pos hx₀ l).trans (hT n hn).2.1
    refine ⟨by exact_mod_cast hd, (hT n hn).2.2.trans ?_⟩
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁.le (by linarith only [hα.1,hν])
      _ = _ := Real.rpow_one _
  have hP₁ : x ≤ P := by
    rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le ((by norm_num : (1 : ℝ) ≤ 7 / 6).trans hα.1)
  have hTX (n : ℕ) (hn : n ∈ T) : 0 < n ∧ n ≤ X :=
    ⟨(hT₀ n hn).1,Nat.le_floor (((hT₀ n hn).2.trans hP₁).trans (by linarith only [hP]))⟩
  have hW (k : ℕ) (hk : W k ≠ 0) : P < (k : ℝ) ∧ (k : ℝ) ≤ 2 * P := by
    have h := abs_fsix_window_discrepancy_support w x Xb hr hP
      (show abs_fsixWindowDiscrepancy w x r P Xb k ≠ 0 from fun h => hk (by simp [W,h]))
    exact ⟨h.1,h.2.le.trans (mul_le_mul_of_nonneg_right hr₂ hP.le)⟩
  have hY : 0 ≤ Y := Real.rpow_nonneg hx₀.le _
  have hDya := norm_bilinear_window_of_dyadic_bounds S T hP
    (show 0 ≤ C * (1 + |Real.log P|) * Y by positivity) hTX c e W hW
  have hD : ‖∑ m ∈ S, ∑ n ∈ T, c m * e n * W (m * n)‖ ≤
      (2 : ℝ) * (Nat.log 2 X + 1 : ℕ) * (C * (1 + |Real.log P|) * Y) := by
    apply hDya
    intro j hj Tj M z hz
    let N := (2 : ℝ) ^ j
    let Sj := S.filter (fun (m : ℕ) => z < (m : ℝ) ∧ (m : ℝ) ≤ 2 * z)
    have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hN₀ := zero_lt_one.trans_le hN
    rcases Tj.eq_empty_or_nonempty with hEmpty | ⟨a,ha⟩
    · rw [hEmpty]
      simp only [Finset.sum_empty,Finset.sum_const_zero,norm_zero]
      positivity
    have hTj (n : ℕ) (hn : n ∈ Tj) : n ∈ T := (Finset.mem_filter.mp hn).1
    have hWithin (n : ℕ) (hn : n ∈ Tj) : (n : ℝ) ∈ Icc N (2 * N) :=
      dyadic_prime_cell_range hn (hT₀ n (hTj n hn)).1
    have hz' : z = P / (2 * N) ∨ z = P / N := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with h | h
      · exact Or.inl h
      · right
        change z = 2 * (P / (2 * N)) at h
        rw [h]
        field_simp [hN₀.ne'] <;> ring
    have hA := hT a (hTj a ha)
    obtain ⟨_,hzN,hlo,hup⟩ := fsix_dyadic_typeII_exponents hx₁ hν.le hν' hStep' hα.1
      (l := l) (u := u) le_rfl le_rfl (show P = x ^ α from rfl) hN₀ hA.2.1 hA.2.2
      (hWithin a ha).1 (hWithin a ha).2 hz'
    have hProd := sixth_typeII_rectangle_large_enough hx₁ hν' hStep' hα.1 rfl hN₀ hz'
    have hEx := sixth_typeII_exponents_at_double_index hx₁ hν.le (hν'.trans (by norm_num)) hlo hup
    let K (m n : ℕ) : ℂ := abs_realRootWindowError w x Xb (m * n)
    let B := x ^ (d / 2)
    have hB : 0 < B := Real.rpow_pos_of_pos hx₀ _
    have hRaw (a b : ℕ → ℂ) (ha : ∀ m ∈ Sj, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2)
        (hb : ∀ n ∈ Tj, ‖b n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
        ‖∑ m ∈ Sj, ∑ n ∈ Tj, a m * b n * K m n‖ ≤ Y := by
      let b' (n : ℕ) := b n / (B : ℂ)
      have hb' (n : ℕ) (hn : n ∈ Tj) : ‖b' n‖ ≤ 1 := by
        simp only [b',norm_div,Complex.norm_real,Real.norm_of_nonneg hB.le]
        exact (div_le_one hB).mpr ((hb n hn).trans
          (hDiv n (hT₀ n (hTj n hn)).1 (hT₀ n (hTj n hn)).2))
      have hRect := hInput z N hN hzN hProd hEx.1 hEx.2 Sj Tj (fun m hm => (Finset.mem_filter.mp hm).2)
        (fun n hn => ⟨(hT n (hTj n hn)).1,hWithin n hn⟩) a b'
        (fun m hm => by simpa only [one_mul] using ha m hm) hb'
      have hE : (∑ m ∈ Sj, ∑ n ∈ Tj, a m * b n * K m n) =
          (B : ℂ) * (∑ m ∈ Sj, ∑ n ∈ Tj, a m * b' n * K m n) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        unfold b'
        have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
        field_simp [hBc] <;> ring
      rw [hE,norm_mul,Complex.norm_real,Real.norm_of_nonneg hB.le]
      refine (mul_le_mul_of_nonneg_left hRect hB.le).trans_eq ?_
      unfold B Y
      rw [← Real.rpow_add hx₀]
      congr 1
      ring
    have h := hLog Sj Tj (fun m => (m.divisors.card : ℝ) ^ 2) (fun n => (n.divisors.card : ℝ) ^ 2)
      (fun m hm => hS m (Finset.mem_filter.mp hm).1) (fun n hn => (hT₀ n (hTj n hn)).1)
      K P Y hP hY hRaw c e (fun m hm => hc m (Finset.mem_filter.mp hm).1) (fun n hn => he n (hTj n hn))
    convert h using 2
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    unfold W K abs_fsixWindowDiscrepancy fsixWindowWeight abs_realRootWindowError ψ
    push_cast
    ring
  apply hD.trans
  have hFactor : 1 ≤ 8 * ((4 + 1) * Real.log x + Real.log 4) + 4 := by
    linarith only [hLogX, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hExp : 1 ≤ Real.exp (4 : ℝ) := Real.one_le_exp (by norm_num)
  have h := hErr α ⟨hα.1,hα.2.trans (by norm_num)⟩ X hX
  refine le_trans ?_ (h.trans_eq (by congr 1; ring))
  change _ ≤ (8 * ((4 + 1) * Real.log x + Real.log 4) + 4) *
    (Real.exp 4 * ((2 : ℝ) * (Nat.log 2 X + 1 : ℕ) * (C * (1 + |Real.log P|) * Y)))
  calc
    _ = 1 * (1 * ((2 : ℝ) * (Nat.log 2 X + 1 : ℕ) * (C * (1 + |Real.log P|) * Y))) := by ring
    _ ≤ _ := by gcongr


theorem abs_recursive_selected_tuple_typeii_of_power (w : AbsCountFamily) {r ν d : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hd : 0 < d)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), ∀ i j : ℕ, i ≤ 2 → j ≤ 2 →
      ∀ (S : Finset (Fin (i + 1) → ℕ)) (T : Finset (Fin (j + 1) → ℕ)),
      ∀ (a : (Fin (i + 1) → ℕ) → ℂ) (b : (Fin (j + 1) → ℕ) → ℂ),
      (∀ u ∈ S, 0 < (∏ k, u k) ∧ ‖a u‖ ≤ 1) →
      (∀ v ∈ T, Squarefree (∏ k, v k) ∧
        x ^ (α - 1 + 3 * ν) < ((∏ k, v k : ℕ) : ℝ) ∧
        ((∏ k, v k : ℕ) : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν) ∧ ‖b v‖ ≤ 1) →
      ∀ (tests : List (LpfBaselinePerron.DirectedComparison (Fin (i + 1) → ℕ) (Fin (j + 1) → ℕ))),
      tests.length ≤ 3 →
      (∀ z ∈ tests, ∀ u ∈ S, ∀ v ∈ T,
        0 < z.2.1 u ∧ 0 < z.2.2 v ∧ (z.2.1 u : ℝ) ≤ x ^ (4 : ℝ) ∧ (z.2.2 v : ℝ) ≤ x ^ (4 : ℝ)) →
      let W (m n : ℕ) : ℂ := abs_fsixWindowDiscrepancy w x r (x ^ α) (w.mass * x) (m * n)
      ‖∑ p ∈ S ×ˢ T, if ∀ z ∈ tests, LpfBaselinePerron.directedComparisonHolds z p then
          a p.1 * b p.2 * W (∏ k, p.1 k) (∏ k, p.2 k) else 0‖ ≤ x ^ (1 - d / 8) := by
  let C := ((8 : ℝ) * (4 + 1) + 8 * Real.log 4 + 4) ^ (3 : ℕ) * Real.exp 12
  have hS₀ := abs_recursive_selected_products_typeii_of_power w hr hr₂ hν hν' hd hTypeII
  have hSave := LpfBaselinePerron.eventually_preserve_power_saving 3 C (show 0 < d / 4 by positivity)
  have hLogLarge := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℝ),hS₀,hSave,hLogLarge] with x hx hS₀ hSave hLogLarge
  intro α hα i j hi hj S T a b hA hB tests hJ hKeys W
  let U (u : Fin (i + 1) → ℕ) := ∏ k, u k
  let V (v : Fin (j + 1) → ℕ) := ∏ k, v k
  have hV (v : Fin (j + 1) → ℕ) (hv : v ∈ T) : 0 < V v ∧ ‖b v‖ ≤ 1 :=
    ⟨Nat.pos_of_ne_zero (hB v hv).1.ne_zero, (hB v hv).2.2.2⟩
  have hRect (c e : ℕ → ℂ)
      (hc : ∀ m ∈ S.image U, ‖c m‖ ≤ 1 * (m.divisors.card : ℝ) ^ i)
      (he : ∀ n ∈ T.image V, ‖e n‖ ≤ 1 * (n.divisors.card : ℝ) ^ j) :
      ‖∑ m ∈ S.image U, ∑ n ∈ T.image V, c m * e n * W m n‖ ≤ x ^ (1 - d / 4) := by
    have hPow {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2) :
        1 * (m.divisors.card : ℝ) ^ k ≤ (m.divisors.card : ℝ) ^ 2 := by
      have hcard : (1 : ℝ) ≤ m.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hm.ne'⟩
      simpa only [one_mul] using pow_le_pow_right₀ hcard hk
    have hm (m : ℕ) (hm : m ∈ S.image U) : 0 < m := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
      exact (hA u hu).1
    have hn (n : ℕ) (hn : n ∈ T.image V) : Squarefree n ∧
        x ^ (α - 1 + 3 * ν) < (n : ℝ) ∧ (n : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν) := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      have h := hB v hv
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    exact hS₀ α hα _ _ hm hn c e
      (fun m hm' => (hc m hm').trans (hPow (hm m hm') hi))
      (fun n hn' => (he n hn').trans (hPow (Nat.pos_of_ne_zero (hn n hn').1.ne_zero) hj))
  have hBound := LpfBaselinePerron.localized_factor_tuple_bilinear_bound S T a b W hx
    (show 0 ≤ (4 : ℝ) by norm_num) zero_le_one zero_le_one hA hV tests hKeys hRect
  let L := 8 * ((4 + 1) * Real.log x + Real.log 4) + 4
  let B := (8 : ℝ) * (4 + 1) + 8 * Real.log 4 + 4
  have hX := Real.log_nonneg hx.le
  have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hL : 1 ≤ L := by unfold L; linarith only [hX,h4]
  have hB : 0 ≤ B := by unfold B; positivity
  have hLB : L ≤ B * Real.log x := by
    unfold L B
    nlinarith only [hLogLarge,mul_nonneg (sub_nonneg.mpr hLogLarge) h4]
  have hExp : Real.exp (4 * (tests.length : ℝ)) ≤ Real.exp 12 := by
    apply Real.exp_le_exp.mpr
    have h : (tests.length : ℝ) ≤ 3 := by exact_mod_cast hJ
    linarith only [h]
  refine hBound.trans (le_trans ?_ (hSave.trans_eq (by congr 1; ring)))
  change L ^ tests.length * (Real.exp (4 * (tests.length : ℝ)) * x ^ (1 - d / 4)) ≤
    C * Real.log x ^ (3 : ℕ) * x ^ (1 - d / 4)
  calc
    _ ≤ (B * Real.log x) ^ 3 * (Real.exp 12 * x ^ (1 - d / 4)) :=
      mul_le_mul ((pow_le_pow_right₀ hL hJ).trans
        (pow_le_pow_left₀ (zero_le_one.trans hL) hLB _))
        (mul_le_mul_of_nonneg_right hExp (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold C B; rw [mul_pow]; ring


set_option maxHeartbeats 1800000 in
theorem abs_recursive_triple_window_transfer_of_power (w : AbsCountFamily) {r ν d : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hd : 0 < d)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), ∀ (i : Fin 4) (P Q R : Finset ℕ),
      let X := ⌊2 * x ^ α⌋₊
      (∀ p ∈ P, p.Prime ∧ p ≤ X) → (∀ q ∈ Q, q.Prime ∧ q ≤ X) → (∀ r ∈ R, r.Prime ∧ r ≤ X) →
      (∀ v ∈ splitTripleRight i P Q R,
        x ^ (α - 1 + 3 * ν) < ((∏ k, v k : ℕ) : ℝ) ∧
          ((∏ k, v k : ℕ) : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν)) →
      let A := abs_fsixWindowDiscrepancy w x r (x ^ α) (w.mass * x)
      |∑ p ∈ P, ∑ q ∈ Q, ∑ s ∈ R, if s < q ∧ q < p then weightedRoughSum A X (p * q * s) s else 0| ≤
        x ^ (1 - d / 8) := by
  have hT := abs_recursive_selected_tuple_typeii_of_power w hr hr₂ hν hν' hd hTypeII
  filter_upwards [eventually_ge_atTop (2 : ℝ), hT] with x hx hT
  intro α hα i P Q R X hP hQ hR hRange A
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hx₀ := zero_lt_one.trans hx₁
  have hα₀ : 0 ≤ α := (by norm_num : (0 : ℝ) ≤ 7 / 6).trans hα.1
  have hX₀ : 1 ≤ X := Nat.le_floor (by
    have h := Real.one_le_rpow hx₁.le hα₀
    change (1 : ℝ) ≤ 2 * x ^ α
    linarith only [h])
  have hX : (X : ℝ) ≤ x ^ (4 : ℝ) := (Nat.floor_le (by positivity)).trans (calc
    2 * x ^ α ≤ x * x ^ α := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x ^ (1 + α) := by rw [Real.rpow_add hx₀,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁.le (by linarith only [hα.2]))
  let S := splitTripleLeft i X P Q R
  let T := splitTripleRight i P Q R
  let c (u : RecursiveFactorTuple) : ℂ := (ArithmeticFunction.moebius (u 0) : ℂ)
  let U (u : RecursiveFactorTuple) := ∏ l, u l
  have hCoord {u : RecursiveFactorTuple} (hu : u ∈ S) :=
    split_triple_left_coordinates hX₀ (fun n hn => ⟨(hP n hn).1.pos,(hP n hn).2⟩)
      (fun n hn => ⟨(hQ n hn).1.pos,(hQ n hn).2⟩) (fun n hn => ⟨(hR n hn).1.pos,(hR n hn).2⟩) hu
  have hRC {v : RecursiveFactorTuple} (hv : v ∈ T) := split_triple_right_coordinates hX₀ hP hQ hR hv
  have hc (u : RecursiveFactorTuple) (hu : u ∈ S) : 0 < U u ∧ ‖c u‖ ≤ 1 := by
    have h := hCoord hu
    refine ⟨?_,?_⟩
    · unfold U
      rw [triple_vector_prod]
      exact Nat.mul_pos (Nat.mul_pos h.1.1 h.2.1.1) h.2.2.1
    · unfold c
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := u 0))
  have hRange' (v : RecursiveFactorTuple) (hv : v ∈ T) :
      Squarefree (U v) ∧ x ^ (α - 1 + 3 * ν) < (U v : ℝ) ∧
        (U v : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν) ∧ ‖(1 : ℂ)‖ ≤ 1 :=
    ⟨(hRC hv).2.2.2,(hRange v hv).1,(hRange v hv).2,by simp⟩
  have hTests : (splitTripleTests i).length ≤ 3 := by fin_cases i <;> decide
  have hKeys (z : LpfBaselinePerron.DirectedComparison RecursiveFactorTuple RecursiveFactorTuple)
      (hz : z ∈ splitTripleTests i) (u : RecursiveFactorTuple) (hu : u ∈ S) (v : RecursiveFactorTuple) (hv : v ∈ T) :
      0 < z.2.1 u ∧ 0 < z.2.2 v ∧ (z.2.1 u : ℝ) ≤ x ^ (4 : ℝ) ∧ (z.2.2 v : ℝ) ≤ x ^ (4 : ℝ) :=
    split_triple_directed_keys hx₁ hX (hCoord hu) ⟨(hRC hv).1,(hRC hv).2.1,(hRC hv).2.2.1⟩ z hz
  have hOut (n : ℕ) (hn : X < n) : A n = 0 := by
    by_contra hn'
    have h := abs_fsix_window_discrepancy_support w x (w.mass * x) hr (Real.rpow_pos_of_pos hx₀ _) hn'
    exact (not_lt_of_ge (Nat.le_floor ((h.2.le).trans (mul_le_mul_of_nonneg_right hr₂ (by positivity))))) hn
  let G (t : RecursiveMobiusTuple) : ℂ := (ArithmeticFunction.moebius t.2.1 : ℂ) *
    (A (t.1.1 * t.1.2.1 * t.1.2.2 * (t.2.1 * t.2.2)) : ℂ)
  have hEq := mobius_triple_term_of_rectangle A X P Q R (fun p hp => (hP p hp).1)
    (fun q hq => (hQ q hq).1) (fun s hs => (hR s hs).1) hOut
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hEq]
  change ‖∑ t ∈ recursiveMobiusTripleSet X P Q R, G t‖ ≤ _
  rw [split_triple_test_eq i X P Q R G]
  refine le_trans ?_ (hT α hα 2 2 le_rfl le_rfl S T c (fun _ => 1) hc hRange' (splitTripleTests i) hTests hKeys)
  apply le_of_eq
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs with hz' <;> try rfl
  have hKeep := (split_triple_test_mem_iff i X P Q R z).mp ⟨hz,hz'⟩
  have hProd := split_triple_factor_product i z hKeep.2
  change G (splitTripleDecode i z) = c z.1 * 1 * (A (U z.1 * U z.2) : ℂ)
  unfold G c U
  rw [mul_one,hProd] <;> rfl


set_option maxHeartbeats 1800000 in
theorem abs_recursive_good_triple_window_lower (w : AbsCountFamily) (hw : True)
    {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hd : 0 < d)
    (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), ∀ (i : Fin 4) (P Q R : Finset ℕ),
      let Y := x ^ α
      let X := ⌊2 * Y⌋₊
      let Xb := w.mass * x
      (∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (p : ℝ) ≤ x ^ (α - 1 + 3 / 1000)) →
      (∀ q ∈ Q, q.Prime ∧ q ≤ X) → (∀ s ∈ R, s.Prime ∧ s ≤ X ∧ x ^ (1 / 32 : ℝ) ≤ (s : ℝ)) →
      (∀ v ∈ splitTripleRight i P Q R,
        x ^ (α - 1 + 3 * ν) < ((∏ k, v k : ℕ) : ℝ) ∧
          ((∏ k, v k : ℕ) : ℝ) ≤ x ^ ((2 - α) / 3 - 2 * ν)) →
      let A := abs_observedTailPrimeWeight w x r Y
      let model p q s :=
        ((rho p : ℝ) / p * ((rho q : ℝ) / q) * ((rho s : ℝ) / s)) *
        ((5607 / 10000 : ℝ) * α / (Real.log (s : ℝ) / Real.log x) * Real.log r - η)
      orderedTripleWeightSum P Q R model - η ≤
        orderedTripleWeightSum P Q R (fun p q s => weightedRoughSum A X (p * q * s) s) / Xb := by
  let I := w.mass
  let ψ := earlyModulusDensity r
  let ψ' := deriv ψ
  obtain ⟨B,hB,hLeft,hRight,hψ,hC,hDer,hBound⟩ := early_modulus_density_model_inputs hr hr₂
  have hMass := early_modulus_density_log_mass hr hr₂
  have hM := recursive_triple_root_model_eventually_lower hη hB ψ ψ' hLeft hRight hψ hC hDer hBound
  have hT := abs_recursive_triple_window_transfer_of_power w hr hr₂ hν hν' hd hTypeII
  have hLarge := (tendsto_rpow_atTop (show 0 < d / 8 by positivity)).eventually_ge_atTop (1 / (I * η))
  filter_upwards [eventually_gt_atTop (1 : ℝ),hM,hT,hLarge] with x hx hM hT hLarge
  intro α hα i P Q R Y X Xb hP hQ hR hBand A model
  let M := logarithmicRootModelWeight Y ψ
  let E := abs_fsixWindowDiscrepancy w x r Y Xb
  let U (a : ℕ → ℝ) := orderedTripleWeightSum P Q R (fun p q s => weightedRoughSum a X (p * q * s) s)
  have hx₀ := zero_lt_one.trans hx
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hY := Real.rpow_pos_of_pos hx₀ α
  have hM₀ : ∀ n, 0 ≤ M n := by
    intro n
    unfold M logarithmicRootModelWeight
    have hψ₀ : 0 ≤ ψ ((n : ℝ) / Y) := div_nonneg
      ((LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.1 _).1 (by positivity)
    positivity
  have hModel : orderedTripleWeightSum P Q R model ≤ U M := by
    apply ordered_triple_weight_sum_mono
    intro p hp q hq s hs hsq hqp
    have h := hM α hα p q s (hP p hp).1 (hQ q hq).1 (hR s hs).1 hsq hqp (hR s hs).2.2 (hP p hp).2.2
    rw [show ∫ t in (1 : ℝ)..2, ψ t = Real.log r from hMass] at h
    exact h.trans (weighted_rough_sum_antitone M hM₀ X (p * q * s) (Nat.le_succ s))
  have hErr : |U E| ≤ x ^ (1 - d / 8) :=
    hT α hα i P Q R (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hQ
      (fun s hs => ⟨(hR s hs).1,(hR s hs).2.1⟩) hBand
  have hTransfer : U A / Xb - U M = U E / Xb := by
    dsimp only [U]
    rw [← ordered_triple_weight_sum_div,← ordered_triple_weight_sum_div,← ordered_triple_weight_sum_sub]
    apply congrArg (orderedTripleWeightSum P Q R)
    funext p q s
    exact rough_weighted_sub_eq_div X (p * q * s) s Xb (fun n => abs_early_observed_model_discrepancy w x r hY hXb)
  have hE : x ^ (1 - d / 8) / Xb ≤ η := by
    have h := (div_le_iff₀ (show 0 < I * η by positivity)).mp hLarge
    have hxD := Real.rpow_pos_of_pos hx₀ (d / 8)
    have hc : (x ^ (1 - d / 8)) * x ^ (d / 8) = x :=
      (Real.rpow_add hx₀ _ _).symm.trans (by rw [sub_add_cancel,Real.rpow_one])
    apply (div_le_iff₀ hXb).mpr
    apply (mul_le_mul_iff_of_pos_right hxD).mp
    rw [hc]
    unfold Xb
    have H' := mul_le_mul_of_nonneg_right h hx₀.le
    calc
      x = 1 * x := (one_mul x).symm
      _ ≤ (x ^ (d / 8) * (I * η)) * x := H'
      _ = _ := by unfold I; ring
  have hMinus : -η ≤ U E / Xb := by
    have h := (div_le_div_of_nonneg_right (abs_le.mp hErr).1 hXb.le)
    rw [neg_div] at h
    exact (neg_le_neg hE).trans h
  change orderedTripleWeightSum P Q R model - η ≤ U A / Xb
  linarith only [hModel,hTransfer,hMinus]


set_option maxHeartbeats 2200000 in
theorem abs_recursive_rosser_grid_third_window (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 2) (hη : 0 < η) (hI : 0 < w.mass)
    (hType : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (u v : SieveCell) {a b A : ℕ} (hA₀ : 0 < A) (hab : a ≤ b) (hbv : b ≤ v.1)
    (ha : 1 / 32 ≤ gridUnit switchingGridScale a)
    (hU : u.1 ≤ u.2) (hV : v.1 ≤ v.2)
    (hU₁ : 1 / 32 ≤ gridUnit switchingGridScale u.1) (hV₁ : 1 / 32 ≤ gridUnit switchingGridScale v.1)
    (hU₂ : gridUnit switchingGridScale u.2 ≤ 1) (hV₂ : gridUnit switchingGridScale v.2 ≤ 1)
    (hA : gridUnit switchingGridScale (u.2 + v.2) ≤ 1 / 2 - ν - gridUnit switchingGridScale A) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      let x : ℝ := n
      let Y := x ^ α
      let P := recursiveGridPrimeWindow x u.1 u.2
      let Q := recursiveGridPrimeWindow x v.1 v.2
      let W (k : ℕ) := abs_observedTailPrimeWeight w x r Y k / (w.mass * x)
      recursiveGridThirdWeight x r α u v * gridUnit switchingGridScale (gridSieveIntegralLower A a b) - η ≤
        recursiveGridPrimeSum x (recursiveGridThirdFiber P Q W ⌊2 * Y⌋₊) a b := by
  have ha₀ : 0 < a := Nat.pos_of_ne_zero (fun h => by
    have h' := ha
    norm_num [h,gridUnit] at h')
  have hlog := Real.log_pos hr
  obtain ⟨e, he, hSieve⟩ := grid_sieve_prime_cell_with_loss_eventually hA₀ ha₀ hab
    (show 0 ≤ 1500 * Real.log r by positivity) (show 0 < η / 2 by positivity)
  have hRosser := abs_recursive_rosser_triple_window_lower w hw hSupport hr hr₂ hd hν hν'
    (show 0 < 1 / 32 by norm_num) he (show 0 < η / 2 by positivity) hI hType
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hc.eventually hSieve,hc.eventually recursive_grid_pair_mass_bounded,hRosser]
    with n hn hSieve hMass hRosser
  intro α hα x Y P Q W
  let R := recursiveGridPrimeWindow x a b
  have hx : 1 < x := by change (1 : ℝ) < (n : ℝ); exact_mod_cast hn
  have hx₀ := zero_lt_one.trans hx
  have hxα : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨(by norm_num : (1 : ℝ) ≤ 7 / 6).trans hα.1,hα.2.trans (by norm_num)⟩
  have hC : recursiveGridThirdWeight x r α u v ∈ Icc (0 : ℝ) (1500 * Real.log r) :=
    recursive_grid_third_weight_mem hα hr (hMass _ _ hU hV hU₁ hV₁ hU₂ hV₂)
  have hP (p : ℕ) (hp : p ∈ P) := recursive_grid_prime_mem hx₀ hp
  have hQ (q : ℕ) (hq : q ∈ Q) := recursive_grid_prime_mem hx₀ hq
  have hR (s : ℕ) (hs : s ∈ R) : s.Prime ∧ x ^ (1 / 32 : ℝ) ≤ (s : ℝ) := by
    have h := recursive_grid_prime_mem hx₀ hs
    exact ⟨h.1,(Real.rpow_le_rpow_of_exponent_le hx.le ha).trans h.2.1.le⟩
  have hProd (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ Q) :
      ((p * q : ℕ) : ℝ) ≤ x ^ (1 / 2 - ν - gridUnit switchingGridScale A) := by
    have h := (mul_mem_real_power_band hx₀ (hP p hp).2 (hQ q hq).2).2
    rw [← gridUnit_add] at h
    rw [Nat.cast_mul]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hx.le hA)
  have hOrd : ∀ q ∈ Q, ∀ s ∈ R, s < q := fun q hq s hs => recursive_grid_prime_order hx.le hbv hs hq
  let K := recursiveGridThirdWeight x r α u v
  let C := K * ∑ s ∈ R, ((rho s : ℝ) / s) *
    (rationalSieveLowerEnvelope (gridUnit switchingGridScale A / (Real.log (s : ℝ) / Real.log x) - 1) - e) /
      (Real.log (s : ℝ) / Real.log x)
  have hL : C - η / 2 ≤ orderedTripleWeightSum P Q R
      (fun p q s => weightedRoughSum W ⌊2 * Y⌋₊ (p * q * s) s) :=
    hRosser α hxα (gridUnit switchingGridScale A) P Q R
      (fun p hp => (hP p hp).1) (fun q hq => (hQ q hq).1) hR hProd hOrd
  have hS : K * gridUnit switchingGridScale (gridSieveIntegralLower A a b) - η / 2 ≤ C := hSieve _ hC
  rw [recursive_grid_third_fiber_sum] at hL
  calc
    _ = (K * gridUnit switchingGridScale (gridSieveIntegralLower A a b) - η / 2) - η / 2 := by
      dsimp only [K]
      ring
    _ ≤ _ := (sub_le_sub_right hS (η / 2)).trans hL


set_option maxHeartbeats 2400000 in
theorem abs_recursive_typeii_grid_third_window (w : AbsCountFamily) (hw : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hη : 0 < η) (hI : 0 < w.mass)
    (hType : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    (u v : SieveCell) {a b : ℕ} (hab : a ≤ b) (hbv : b ≤ v.1)
    (ha : 1 / 32 ≤ gridUnit switchingGridScale a)
    (hU : u.1 ≤ u.2) (hV : v.1 ≤ v.2)
    (hU₁ : 1 / 32 ≤ gridUnit switchingGridScale u.1) (hV₁ : 1 / 32 ≤ gridUnit switchingGridScale v.1)
    (hU₂ : gridUnit switchingGridScale u.2 ≤ 1) (hV₂ : gridUnit switchingGridScale v.2 ≤ 1) (i : Fin 4) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      gridUnit switchingGridScale u.2 ≤ α - 1 + 3 / 1000 →
      α - 1 + 3 * ν ≤ selectedTripleEndpoint i (gridUnit switchingGridScale u.1)
        (gridUnit switchingGridScale v.1) (gridUnit switchingGridScale a) →
      selectedTripleEndpoint i (gridUnit switchingGridScale u.2)
        (gridUnit switchingGridScale v.2) (gridUnit switchingGridScale b) ≤ (2 - α) / 3 - 2 * ν →
      let x : ℝ := n
      let Y := x ^ α
      let P := recursiveGridPrimeWindow x u.1 u.2
      let Q := recursiveGridPrimeWindow x v.1 v.2
      let W (k : ℕ) := abs_observedTailPrimeWeight w x r Y k / (w.mass * x)
      recursiveGridThirdWeight x r α u v * gridUnit switchingGridScale (gridGoodIntegralLower a b) - η ≤
        recursiveGridPrimeSum x (recursiveGridThirdFiber P Q W ⌊2 * Y⌋₊) a b := by
  have ha₀ : 0 < a := Nat.pos_of_ne_zero (fun h => by
    have h' := ha
    norm_num [h,gridUnit] at h')
  let ε := η / (3 * (1 + 1500 * Real.log r))
  let e := η / 120000
  have hlog := Real.log_pos hr
  have hε : 0 < ε := by unfold ε; positivity
  have he : 0 < e := by unfold e; positivity
  have hGood := grid_good_prime_cell_eventually ha₀ hab hε
  have hTransfer := abs_recursive_good_triple_window_lower w hw hr hr₂ hν hν' hd he hI hType
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hc.eventually hGood,hc.eventually recursive_grid_pair_mass_bounded,
    hc.eventually recursive_grid_prime_mass_bounded,hc.eventually hTransfer] with n hn hGood hPair hMass hTransfer
  intro α hα hPex hMin hMax x Y P Q W
  let R := recursiveGridPrimeWindow x a b
  let X := ⌊2 * Y⌋₊
  let ρ := recursiveGridRho
  let β (s : ℕ) := Real.log (s : ℝ) / Real.log x
  let C := recursiveGridThirdWeight x r α u v
  let L := α * Real.log r
  have hx : 1 < x := by change (1 : ℝ) < (n : ℝ); exact_mod_cast hn
  have hx₀ := zero_lt_one.trans hx
  have hA : 1 ≤ α := (by norm_num : (1 : ℝ) ≤ 7 / 6).trans hα.1
  have hb₁ : gridUnit switchingGridScale b ≤ 1 := (gridUnit_mono _ (hbv.trans hV)).trans hV₂
  have hX {k : ℕ} (hk : (k : ℝ) ≤ x ^ (1 : ℝ)) : k ≤ X := by
    have hY : 0 ≤ Y := Real.rpow_nonneg hx₀.le _
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).2
    exact hk.trans ((Real.rpow_le_rpow_of_exponent_le hx.le hA).trans (by change Y ≤ 2 * Y; linarith only [hY]))
  have hPQ := hPair u v hU hV hU₁ hV₁ hU₂ hV₂
  have hC : C ∈ Icc (0 : ℝ) (1500 * Real.log r) := recursive_grid_third_weight_mem hα hr hPQ
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ X ∧ (p : ℝ) ≤ x ^ (α - 1 + 3 / 1000) := by
    have h := recursive_grid_prime_mem hx₀ hp
    exact ⟨h.1,hX (h.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hU₂)),
      h.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hPex)⟩
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q ≤ X := by
    have h := recursive_grid_prime_mem hx₀ hq
    exact ⟨h.1,hX (h.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hV₂))⟩
  have hR (s : ℕ) (hs : s ∈ R) : s.Prime ∧ s ≤ X ∧ x ^ (1 / 32 : ℝ) ≤ (s : ℝ) := by
    have h := recursive_grid_prime_mem hx₀ hs
    exact ⟨h.1,hX (h.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hb₁)),
      (Real.rpow_le_rpow_of_exponent_le hx.le ha).trans h.2.1.le⟩
  have hProd (t : RecursiveFactorTuple) (ht : t ∈ splitTripleRight i P Q R) :=
    split_triple_right_product_band hx i hMin hMax ht
  have hOrd : ∀ q ∈ Q, ∀ s ∈ R, s < q := fun q hq s hs => recursive_grid_prime_order hx.le hbv hs hq
  have hT := hTransfer α hα i P Q R hP hQ hR hProd
  let F (s : ℕ) := ρ s * ((5607 / 10000 : ℝ) * L / β s - e)
  have hSum : orderedTripleWeightSum P Q R (fun p q s => ρ p * ρ q * ρ s *
      ((5607 / 10000 : ℝ) * α / β s * Real.log r - e)) =
      C * (goodBuchstabWeight * recursiveGridPrimeSum x (fun s => ρ s / β s) a b) -
        (e * orderedPairWeightSum P Q ρ) * (∑ s ∈ R, ρ s) := by
    have hEq : ∀ p q s, ρ p * ρ q * ρ s * ((5607 / 10000 : ℝ) * α / β s * Real.log r - e) =
        ρ p * ρ q * F s := by intro p q s; dsimp only [L,F]; ring
    simp only [hEq, ordered_triple_factor_third ρ F hOrd]
    unfold F
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    change _ = _ - _
    have hFirst : (∑ s ∈ R, ρ s * (5607 / 10000 * L / β s)) =
        (L * goodBuchstabWeight) * ∑ s ∈ R, ρ s / β s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold goodBuchstabWeight
      ring
    rw [hFirst, show (∑ s ∈ R, ρ s * e) = e * ∑ s ∈ R, ρ s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)]
    dsimp only [C,recursiveGridThirdWeight,L,P,Q,R,ρ,recursiveGridPrimeSum,recursiveGridPrimeWindow]
    ring
  change orderedTripleWeightSum P Q R
    (fun p q s => ρ p * ρ q * ρ s * ((5607 / 10000 : ℝ) * α / β s * Real.log r - e)) - e ≤
      orderedTripleWeightSum P Q R _ / _ at hT
  rw [hSum, ← recursive_triple_weight_normalized, recursive_grid_third_fiber_sum] at hT
  have hLower := mul_le_mul_of_nonneg_left hGood hC.1
  have hEps := mul_le_mul_of_nonneg_right hC.2 hε.le
  have hEps' : C * ε ≤ η / 3 := by
    have hpos : 0 < 3 * (1 + 1500 * Real.log r) := by positivity
    have hE : (3 * (1 + 1500 * Real.log r)) * ε = η := by
      unfold ε
      field_simp [hpos.ne']
    nlinarith only [hEps,hE,hε.le]
  have hCost : (e * orderedPairWeightSum P Q ρ) * (∑ s ∈ R, ρ s) + e ≤ η / 2 := by
    have hM := hMass a b hab ha hb₁
    have hm := Finset.sum_nonneg (s := R) (f := ρ) (fun s _ => by unfold ρ recursiveGridRho; positivity)
    have h0 := mul_le_mul hPQ.2 hM hm (by norm_num : (0 : ℝ) ≤ 1089)
    have h1 := mul_le_mul_of_nonneg_left h0 he.le
    unfold e at h1 ⊢
    nlinarith only [h1,hη]
  change C * (goodBuchstabWeight * recursiveGridPrimeSum x (fun p => ρ p / β p) a b) -
    (e * orderedPairWeightSum P Q ρ) * (∑ s ∈ R, ρ s) - e ≤
    recursiveGridPrimeSum x (recursiveGridThirdFiber P Q W X) a b at hT
  change C * (gridUnit switchingGridScale (gridGoodIntegralLower a b) - ε) ≤
    C * (goodBuchstabWeight * recursiveGridPrimeSum x (fun p => ρ p / β p) a b) at hLower
  change C * gridUnit switchingGridScale (gridGoodIntegralLower a b) - η ≤
    recursiveGridPrimeSum x (recursiveGridThirdFiber P Q W X) a b
  rw [mul_sub] at hLower
  linarith only [hLower,hT,hCost,hEps',hη.le]


def abs_recursiveGridObservedThird (w : AbsCountFamily) (x r α : ℝ) (u v : SieveCell) (a b : ℕ) : ℝ :=
  let Y := x ^ α
  let P := recursiveGridPrimeWindow x u.1 u.2
  let Q := recursiveGridPrimeWindow x v.1 v.2
  let W (k : ℕ) := abs_observedTailPrimeWeight w x r Y k / (w.mass * x)
  recursiveGridPrimeSum x (recursiveGridThirdFiber P Q W ⌊2 * Y⌋₊) a b


set_option maxHeartbeats 2500000 in
theorem abs_recursive_actual_grid_third_lower (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {l t : ℕ} (hlt : l ≤ t) (hL : 1 / 32 ≤ gridUnit switchingGridScale l)
    (u v band : SieveCell) (htv : t ≤ v.1)
    (hU : u.1 ≤ u.2) (hV : v.1 ≤ v.2)
    (hU₁ : 1 / 32 ≤ gridUnit switchingGridScale u.1) (hV₁ : 1 / 32 ≤ gridUnit switchingGridScale v.1)
    (hU₂ : gridUnit switchingGridScale u.2 ≤ 1) (hV₂ : gridUnit switchingGridScale v.2 ≤ 1)
    (hA₀ : 0 < switchingGridScale / 2 - (u.2 + v.2) - 1)
    (hA : gridUnit switchingGridScale (u.2 + v.2) ≤ 1 / 2 - ν -
      gridUnit switchingGridScale (switchingGridScale / 2 - (u.2 + v.2) - 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      gridUnit switchingGridScale u.2 ≤ α - 1 + 3 / 1000 →
      α - 1 + 3 * ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      recursiveGridThirdWeight n r α u v * gridUnit switchingGridScale (gridThirdPrimeLower l t u v band) - η ≤
        abs_recursiveGridObservedThird w n r α u v l t := by
  let S := switchingGridScale
  let A := S / 2 - (u.2 + v.2) - 1
  let ε := η / 7
  have hε : 0 < ε := by unfold ε; positivity
  have hl : 0 < l := Nat.pos_of_ne_zero (fun h => by have h' := hL; norm_num [h,gridUnit] at h')
  have hRosser : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Finset.Icc l t, ∀ b ∈ Finset.Icc a t,
      ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
        recursiveGridThirdWeight n r α u v * gridUnit S (gridSieveIntegralLower A a b) - ε ≤
          abs_recursiveGridObservedThird w n r α u v a b := by
    refine (eventually_all_finset _).2 fun a ha => (eventually_all_finset _).2 fun b hb => ?_
    obtain ⟨ha₀,_⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hab,hbt⟩ := Finset.mem_Icc.mp hb
    exact abs_recursive_rosser_grid_third_window w hw hSupport hr hr₂ hd hν.le (hν'.trans (by norm_num)) hε hI hTypeI
      u v hA₀ hab (hbt.trans htv) (hL.trans (gridUnit_mono _ ha₀)) hU hV hU₁ hV₁ hU₂ hV₂ hA
  have hGood : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Finset.Icc l t, ∀ b ∈ Finset.Icc a t, ∀ i : Fin 4,
      ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), gridUnit S u.2 ≤ α - 1 + 3 / 1000 →
        α - 1 + 3 * ν ≤ selectedTripleEndpoint i (gridUnit S u.1) (gridUnit S v.1) (gridUnit S a) →
        selectedTripleEndpoint i (gridUnit S u.2) (gridUnit S v.2) (gridUnit S b) ≤ (2 - α) / 3 - 2 * ν →
        recursiveGridThirdWeight n r α u v * gridUnit S (gridGoodIntegralLower a b) - ε ≤
          abs_recursiveGridObservedThird w n r α u v a b := by
    refine (eventually_all_finset _).2 fun a ha => (eventually_all_finset _).2 fun b hb => eventually_all.2 fun i => ?_
    obtain ⟨ha₀,_⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hab,hbt⟩ := Finset.mem_Icc.mp hb
    exact abs_recursive_typeii_grid_third_window w hw hr hr₂ hd hν hν' hε hI hTypeII u v
      hab (hbt.trans htv) (hL.trans (gridUnit_mono _ ha₀)) hU hV hU₁ hV₁ hU₂ hV₂ i
  filter_upwards [eventually_ge_atTop (1 : ℕ),hRosser,hGood] with n hn hRosser hGood
  intro α hα hu hLo hHi
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let K := recursiveGridThirdWeight n r α u v
  let Y := (n : ℝ) ^ α
  let P := recursiveGridPrimeWindow n u.1 u.2
  let Q := recursiveGridPrimeWindow n v.1 v.2
  let W (k : ℕ) := abs_observedTailPrimeWeight w n r Y k / (w.mass * (n : ℝ))
  let F := recursiveGridThirdFiber P Q W ⌊2 * Y⌋₊
  have hR (a b : ℕ) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ t) :=
    hRosser a (Finset.mem_Icc.mpr ⟨ha,hab.trans hb⟩) b (Finset.mem_Icc.mpr ⟨hab,hb⟩) α hα
  have hT (a b : ℕ) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ t) (i : Fin 4)
      (hm : α - 1 + 3 * ν ≤ selectedTripleEndpoint i (gridUnit S u.1) (gridUnit S v.1) (gridUnit S a))
      (hM : selectedTripleEndpoint i (gridUnit S u.2) (gridUnit S v.2) (gridUnit S b) ≤ (2 - α) / 3 - 2 * ν) :=
    hGood a (Finset.mem_Icc.mpr ⟨ha,hab.trans hb⟩) b (Finset.mem_Icc.mpr ⟨hab,hb⟩) i α hα hu hm hM
  have hAll (he : sieveCellWithin (u.1 + v.1,u.2 + v.2) band = true) :
      K * gridUnit S (gridGoodIntegralLower l t) - ε ≤ recursiveGridPrimeSum n F l t := by
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true he
    have h₁' := hLo.trans (gridUnit_mono S h₁)
    have h₂' := (gridUnit_mono S h₂).trans hHi
    rw [gridUnit_add] at h₁' h₂'
    exact hT l t le_rfl hlt le_rfl 0
      (by simpa only [selectedTripleEndpoint,if_true] using h₁')
      (by simpa only [selectedTripleEndpoint,if_true] using h₂')
  have hPieces (q : SieveCell) (hq : q ∈ [u,v,(u.1 + v.1,u.2 + v.2)]) (a b : ℕ)
      (ha : l ≤ a) (hqa : (gridProjectedBand l t q band).1 ≤ a) (hab : a ≤ b)
      (hb : b ≤ (gridProjectedBand l t q band).2) :
      K * gridUnit S (gridGoodIntegralLower a b) - ε ≤ recursiveGridPrimeSum n F a b := by
    obtain ⟨i,hm,hM⟩ := recursive_projected_typeii_choice hl hab u v q band hU hV hq hqa hb ⟨hLo,hHi⟩
    exact hT a b ha hab (hb.trans (min_le_left _ _)) i hm hM
  have h := grid_third_prime_discrete_le hx hε.le hl hlt u v band F hR hAll hPieces
  simpa only [abs_recursiveGridObservedThird, show 7 * ε = η by unfold ε; ring] using h


set_option maxHeartbeats 3000000 in
theorem abs_recursive_grid_third_cell_observed_bound (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {l t : ℕ} (hlt : l ≤ t) (hG : 1 / 32 ≤ gridUnit switchingGridScale l) (hT : gridUnit switchingGridScale t ≤ 1 / 6)
    (hA : 0 < switchingGridScale / 2 - (t + t) - 1) (band : SieveCell)
    {i j : ℕ} (hi : i < 64) (hji : j ≤ i) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      α - 1 + 3 * ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      (α * Real.log r) * gridUnit switchingGridScale (gridTripleCellLower l t band i j) - η ≤
        abs_recursiveGridObservedThird w n r α (switchingGridCell l t 64 i) (switchingGridCell l t 64 j) l (gridEndpoint l t 64 j) := by
  let S := switchingGridScale
  let u := switchingGridCell l t 64 i
  let v := switchingGridCell l t 64 j
  let m := if i = j then recursiveGridPairMassLower u v / 2 else recursiveGridPairMassLower u v
  let g := gridThirdPrimeLower l v.1 u v band
  let c := (5 / 4 : ℝ) * Real.log r
  have hS : 0 < S := by decide
  have hl : 0 < l := Nat.pos_of_ne_zero (fun h => by have h' := hG; norm_num [h,gridUnit] at h')
  have hC : 0 ≤ c := by unfold c; have h := Real.log_pos hr; positivity
  have h0 (a : ℕ) : l ≤ gridEndpoint l t 64 a := by
    unfold gridEndpoint
    exact Nat.le_add_right _ _
  have h64 : gridEndpoint l t 64 64 = t := by simp [gridEndpoint,Nat.add_sub_of_le hlt]
  have hEnd (a : ℕ) (ha : a < 64) : gridEndpoint l t 64 (a + 1) ≤ t :=
    (gridEndpoint_mono l t 64 (Nat.succ_le_of_lt ha)).trans_eq h64
  have huv₁ : l ≤ u.1 ∧ l ≤ v.1 := ⟨h0 i,h0 j⟩
  have huv₂ : u.2 ≤ t ∧ v.2 ≤ t := ⟨hEnd i hi,hEnd j (hji.trans_lt hi)⟩
  have hU : u.1 ≤ u.2 := gridEndpoint_mono _ _ _ (Nat.le_succ i)
  have hV : v.1 ≤ v.2 := gridEndpoint_mono _ _ _ (Nat.le_succ j)
  have hu₀ : 0 < u.1 := hl.trans_le huv₁.1
  have hv₀ : 0 < v.1 := hl.trans_le huv₁.2
  have hAU : 0 < S / 2 - (u.2 + v.2) - 1 := by
    have h := Nat.add_le_add huv₂.1 huv₂.2
    omega
  have hThird := abs_recursive_actual_grid_third_lower w hw hSupport hr hr₂ hd hν hν' (show 0 < η / 2 by positivity)
    hI hTypeI hTypeII huv₁.2 hG u v band le_rfl hU hV (hG.trans (gridUnit_mono S huv₁.1))
      (hG.trans (gridUnit_mono S huv₁.2)) ((gridUnit_mono S huv₂.1).trans (hT.trans (by norm_num)))
      ((gridUnit_mono S huv₂.2).trans (hT.trans (by norm_num))) hAU (recursive_grid_rosser_gap hAU hνg)
  let e := (η / 2) / ((c + 1) * (gridUnit S g + 1))
  have hE := recursive_grid_mul_loss (F := gridUnit S m) hC (gridUnit_nonneg S g) (show 0 < η / 2 by positivity)
  let tc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPair : ∀ᶠ n : ℕ in atTop, gridUnit S m - e ≤
      orderedPairWeightSum (recursiveGridPrimeWindow n u.1 u.2) (recursiveGridPrimeWindow n v.1 v.2) recursiveGridRho := by
    by_cases h : i = j
    · subst j
      simpa only [u,v,m,e,S,if_true] using
        (tc.eventually (recursive_grid_pair_lower_diagonal (u := u) (η := e) hu₀ hU hE.1))
    · have hSep : v.2 ≤ u.1 :=
        gridEndpoint_mono _ _ _ (Nat.succ_le_of_lt (lt_of_le_of_ne hji (Ne.symm h)))
      simpa only [m,e,S,if_neg h] using
        (tc.eventually (recursive_grid_pair_lower_separated (η := e) hu₀ hU hv₀ hV hSep hE.1))
  filter_upwards [hThird,hPair] with n hThird hPair
  intro α hα hLo hHi
  have hP : gridUnit S u.2 ≤ α - 1 + 3 / 1000 := by
    have H := (gridUnit_mono S huv₂.1).trans hT
    linarith only [H,hα.1]
  have hL : α * Real.log r ∈ Icc (0 : ℝ) c :=
    ⟨mul_nonneg ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans hα.1) (Real.log_nonneg hr.le),
      mul_le_mul_of_nonneg_right (hα.2.trans (by norm_num)) (Real.log_nonneg hr.le)⟩
  have hMass := hE.2 (α * Real.log r) hL _ hPair
  have hMain := hThird α hα hP hLo hHi
  have hNum : gridUnit S (gridTripleCellLower l t band i j) ≤ gridUnit S m * gridUnit S g :=
    (grid_multiplication_bounds hS m g).1
  have h := mul_le_mul_of_nonneg_left hNum hL.1
  let G := orderedPairWeightSum (recursiveGridPrimeWindow n u.1 u.2)
    (recursiveGridPrimeWindow n v.1 v.2) recursiveGridRho
  change (α * Real.log r) * G * gridUnit S g - η / 2 ≤ abs_recursiveGridObservedThird w n r α u v l v.1 at hMain
  change (α * Real.log r) * G * gridUnit S g ≥ _ at hMass
  change _ ≤ abs_recursiveGridObservedThird w n r α u v l v.1
  calc
    _ ≤ (α * Real.log r) * (gridUnit S m * gridUnit S g) - η := sub_le_sub_right h η
    _ = ((α * Real.log r) * gridUnit S m * gridUnit S g - η / 2) - η / 2 := by ring
    _ ≤ (α * Real.log r) * G * gridUnit S g - η / 2 := sub_le_sub_right hMass _
    _ ≤ _ := hMain


set_option maxHeartbeats 2200000 in
theorem abs_recursive_grid_triple_observed_lower (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {l t : ℕ} (hlt : l ≤ t) (hG : 1 / 32 ≤ gridUnit switchingGridScale l) (hT : gridUnit switchingGridScale t ≤ 1 / 6)
    (hA : 0 < switchingGridScale / 2 - (t + t) - 1) (band : SieveCell) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      α - 1 + 3 * ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      let x : ℝ := n
      let Y := x ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w x r Y k / (w.mass * x)
      let P := recursiveGridPrimeWindow x l t
      (α * Real.log r) * gridUnit switchingGridScale (gridTripleIntegralLower l t band) - η ≤
        ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q < p), ∑ s ∈ earlyPrimeEdges (recursivePrimeGridCut x l) q,
          weightedRoughSum W ⌊2 * Y⌋₊ (p * q * s) s := by
  let S := switchingGridScale
  let e := η / 2080
  have he : 0 < e := by unfold e; positivity
  let R (i j : ℕ) := gridTripleCellLower l t band i j
  let O (n : ℕ) (α : ℝ) (i j : ℕ) :=
    abs_recursiveGridObservedThird w n r α (switchingGridCell l t 64 i) (switchingGridCell l t 64 j) l (gridEndpoint l t 64 j)
  have hCells : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range 64, ∀ j ∈ Finset.range (i + 1),
      ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), α - 1 + 3 * ν ≤ gridUnit S band.1 →
        gridUnit S band.2 ≤ (2 - α) / 3 - 2 * ν →
        (α * Real.log r) * gridUnit S (R i j) - e ≤ O n α i j := by
    refine (eventually_all_finset _).2 fun i hi => (eventually_all_finset _).2 fun j hj => ?_
    exact abs_recursive_grid_third_cell_observed_bound w hw hSupport hr hr₂ hd hν hν' hνg he
      hI hTypeI hTypeII hlt hG hT hA band (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hCells] with n hn hCells
  intro α hα hLo hHi x Y W P
  have hx : 1 ≤ x := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hW (k : ℕ) : 0 ≤ W k := by
    apply div_nonneg (abs_observed_tail_prime_weight_nonneg w hw (zero_lt_one.trans_le hn) hSupport hr Y k)
    exact mul_nonneg hI.le (zero_le_one.trans hx)
  have hT := recursive_ordered_triple_mass_cells hx hlt (show 0 < (64 : ℕ) by decide) W hW ⌊2 * Y⌋₊
  refine le_trans ?_ hT
  have h := Finset.sum_le_sum (s := Finset.range 64) fun i hi =>
    Finset.sum_le_sum (s := Finset.range (i + 1)) fun j hj => hCells i hi j hj α hα hLo hHi
  have hScale : (α * Real.log r) * gridUnit S (gridTripleIntegralLower l t band) - η =
      ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range (i + 1), ((α * Real.log r) * gridUnit S (R i j) - e) := by
    simp only [gridTripleIntegralLower,grid_unit_list_sum,Finset.mul_sum,R,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    rw [← Finset.sum_mul,← Nat.cast_sum,show (∑ i ∈ Finset.range 64, (i + 1)) = (2080 : ℕ) by decide,
      Nat.cast_ofNat,show (2080 : ℝ) * e = η by unfold e; ring]
  rw [hScale]
  exact h


set_option maxHeartbeats 2300000 in
theorem abs_recursive_fixed_bases_observed_eventually (w : AbsCountFamily) {r ν d η : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hd : 0 < d) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      let P := x ^ α
      let X := ⌊2 * P⌋₊
      let γ := recursiveGamma α ν
      let τ := recursiveTau α ν
      let a := recursiveLowerBand α ν
      let z₀ := ⌊x ^ γ⌋₊ + 1
      let zτ := ⌊x ^ τ⌋₊ + 1
      let zₐ := ⌊x ^ a⌋₊ + 1
      let A (k : ℕ) := abs_observedTailPrimeWeight w x r P k / (w.mass * x)
      let C := α / γ * Real.log r
      weightedRoughSum A X 1 z₀ - earlyOneFixed A X z₀ zτ + earlyTwoFixed A X z₀ zτ ≤
        C * recursiveBasePolynomial (Real.log (τ / γ)) + η ∧
      (5607 / 10000 : ℝ) * C * Real.log (a / τ) - η ≤
        ∑ p ∈ earlyPrimeEdges zτ zₐ, weightedRoughSum A X p z₀ := by
  let e := η / 4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨B,hB,hLeft,hRight,hψ,hC,hD,hBound⟩ := early_modulus_density_model_inputs hr hr₂
  have hBases := recursive_fixed_bases_model_eventually he hB (earlyModulusDensity r) (deriv (earlyModulusDensity r))
    hLeft hRight hψ hC hD hBound
  have hMass := early_modulus_density_log_mass hr hr₂
  have hType := abs_early_normalized_rough_comparison_of_source_power w hr hr₂ hν (hν'.trans (by norm_num)) hd he hI hTypeI hTypeII
  have hBig := (tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).eventually_ge_atTop (4 : ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℝ),hBig,hBases,hType] with x hx hBig hBases hType
  intro α hα P X γ τ a z₀ zτ zₐ A C
  have hνI : ν ∈ Icc (0 : ℝ) (1 / 1000) := ⟨hν.le,hν'⟩
  have hx₀ := zero_lt_one.trans hx
  have hα' : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨(by norm_num : (1 : ℝ) ≤ 7 / 6).trans hα.1,hα.2.trans (by norm_num)⟩
  have hP : 4 * x ≤ P := calc
    _ ≤ x ^ (1 / 6 : ℝ) * x := mul_le_mul_of_nonneg_right hBig hx₀.le
    _ = x ^ ((1 / 6 : ℝ) + 1) := by rw [Real.rpow_add hx₀,Real.rpow_one]
    _ ≤ P := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hα.1])
  obtain ⟨hz,hCrs⟩ := recursive_cutoff_crossing_range hx hα hνI
  let M := logarithmicRootModelWeight P (earlyModulusDensity r)
  have hRaw := hType α hα' hP z₀ hz hCrs
  have hCmp := recursive_fixed_cutoff_model_comparisons hx hα hνI A M X (fun U hU => hRaw U hU)
  have hB := hBases α hα ν hνI
  rw [hMass] at hB
  change _ ≤ C * recursiveBasePolynomial (Real.log (τ / γ)) + e ∧
    (5607 / 10000 : ℝ) * C * Real.log (a / τ) - e ≤ _ at hB
  have hBudget : 4 * e = η := by unfold e; ring
  exact ⟨by linarith only [hCmp.1,hB.1,hBudget],by linarith only [hCmp.2,hB.2,hBudget,he]⟩


set_option maxHeartbeats 2100000 in
theorem abs_recursive_observed_prefixes_mass_eventually (w : AbsCountFamily) {r ν d η J : ℝ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hd : 0 < d)
    (hη : 0 < η) (hJ : 0 ≤ J) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50), ∀ U : Finset ℕ,
      (∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ x ^ recursiveXi α ν ∧ u.primeFactors.card ≤ 2 ∧
        ∀ p ∈ u.primeFactors, x ^ (1 / 32 : ℝ) ≤ (p : ℝ)) →
      (∑ u ∈ U, ((rho u : ℝ) / u)) ≤ J →
      let P := x ^ α
      let X := ⌊2 * P⌋₊
      let γ := recursiveGamma α ν
      let z₀ := ⌊x ^ γ⌋₊ + 1
      let A (k : ℕ) := abs_observedTailPrimeWeight w x r P k / (w.mass * x)
      let C := α / γ * Real.log r
      let G := ∑ u ∈ U, ((rho u : ℝ) / u)
      (5607 / 10000 : ℝ) * C * G - η ≤ ∑ u ∈ U, weightedRoughSum A X u z₀ ∧
      (∑ u ∈ U, weightedRoughSum A X u z₀) ≤ (5617 / 10000 : ℝ) * C * G + η := by
  let ε := η / (2 * (J + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hE : ε * J ≤ η / 2 := by
    have h : ε * (J + 1) = η / 2 := by unfold ε; field_simp [show J + 1 ≠ 0 by positivity]
    nlinarith only [h,hε]
  obtain ⟨B,hB,hLeft,hRight,hψ,hC,hD,hBound⟩ := early_modulus_density_model_inputs hr hr₂
  have hModel := recursive_prefix_model_uniform hε hB (earlyModulusDensity r) (deriv (earlyModulusDensity r))
    hLeft hRight hψ hC hD hBound
  have hMass := early_modulus_density_log_mass hr hr₂
  have hType := abs_early_normalized_rough_comparison_of_source_power w hr hr₂ hν (hν'.trans (by norm_num)) hd
    (show 0 < η / 2 by positivity) hI hTypeI hTypeII
  have hBig := (tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).eventually_ge_atTop (4 : ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℝ),hBig,hModel,hType] with x hx hBig hModel hType
  intro α hα U hU hJ' P X γ z₀ A C G
  have hνI : ν ∈ Icc (0 : ℝ) (1 / 1000) := ⟨hν.le,hν'⟩
  have hx₀ := zero_lt_one.trans hx
  have hα' : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨(by norm_num : (1 : ℝ) ≤ 7 / 6).trans hα.1,hα.2.trans (by norm_num)⟩
  have hP : 4 * x ≤ P := calc
    _ ≤ x ^ (1 / 6 : ℝ) * x := mul_le_mul_of_nonneg_right hBig hx₀.le
    _ = x ^ ((1 / 6 : ℝ) + 1) := by rw [Real.rpow_add hx₀,Real.rpow_one]
    _ ≤ P := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hα.1])
  obtain ⟨hz,hCrs⟩ := recursive_cutoff_crossing_range hx hα hνI
  let M := logarithmicRootModelWeight P (earlyModulusDensity r)
  have hRaw := hType α hα' hP z₀ hz hCrs U (fun u hu => ⟨(hU u hu).1,(hU u hu).2.1⟩)
  simp only [weighted_rough_sum_discrepancy,Finset.sum_sub_distrib] at hRaw
  have hγ : 0 < γ := (by norm_num : (0 : ℝ) < 1 / 32).trans_le (recursive_fixed_interval_scales hα hνI).1
  have hc : 0 ≤ α / γ * Real.log r := mul_nonneg (div_nonneg (zero_le_one.trans hα'.1) hγ.le) (Real.log_nonneg hr.le)
  have hTerm (u : ℕ) (hu : u ∈ U) :
      ((rho u : ℝ) / u) * ((5607 / 10000 : ℝ) * C - ε) ≤ weightedRoughSum M X u z₀ ∧
      weightedRoughSum M X u z₀ ≤ ((rho u : ℝ) / u) * ((5617 / 10000 : ℝ) * C + ε) := by
    obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := hU u hu
    have h := hModel α hα ν hνI u hu₀ hu₁ hu₂ hu₃
    rw [hMass] at h
    obtain ⟨hLo,hHi⟩ := recursive_prefix_buchstab_bounds hx hα hνI hu₀ hu₁
    have hLower := mul_le_mul_of_nonneg_right hLo hc
    have hUpper := mul_le_mul_of_nonneg_right hHi hc
    have hρ : 0 ≤ (rho u : ℝ) / u := by positivity
    refine ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ ε) hρ).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hρ)⟩ <;>
      dsimp only [C] <;> nlinarith only [hLower,hUpper]
  have hLower := Finset.sum_le_sum (fun u hu => (hTerm u hu).1)
  have hUpper := Finset.sum_le_sum (fun u hu => (hTerm u hu).2)
  rw [← Finset.sum_mul] at hLower hUpper
  have hBudget := (mul_le_mul_of_nonneg_left hJ' hε.le).trans hE
  exact ⟨by nlinarith only [hLower,(abs_le.mp hRaw).1,hBudget],
    by nlinarith only [hUpper,(abs_le.mp hRaw).2,hBudget]⟩


set_option maxHeartbeats 1900000 in
theorem abs_recursive_grid_pair_observed_universal (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 ≤ ν) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (u v : SieveCell) (hU : u.1 ≤ u.2) (hV : v.1 ≤ v.2)
    (hU₁ : 1 / 32 ≤ gridUnit switchingGridScale u.1) (hV₁ : 1 / 32 ≤ gridUnit switchingGridScale v.1)
    (hU₂ : gridUnit switchingGridScale u.2 ≤ 1) (hV₂ : gridUnit switchingGridScale v.2 ≤ 1)
    (hGap : 0 < switchingGridScale / 2 - (u.2 + v.2) - 1) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      recursiveGridObservedPairs W ⌊2 * P⌋₊ (recursiveGridPrimeWindow n u.1 u.2)
        (recursiveGridPrimeWindow n v.1 v.2) ≤
      recursiveGridThirdWeight n r α u v * gridUnit switchingGridScale (recursiveGridUniversalPairUpper u v) + η := by
  let S := switchingGridScale
  let σ := gridUnit S v.1
  let δ := gridUnit S (S / 2 - (u.2 + v.2) - 1)
  let e := η / (2 * 1090)
  have hv : 0 < v.1 := Nat.pos_of_ne_zero (fun h => by norm_num [h,gridUnit] at hV₁)
  have hσ : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 32).trans_le hV₁
  have hδ : 0 < δ := gridUnit_pos (by decide : 0 < S) hGap
  have hν' : ν ≤ 1 / 2 := hνg.trans (by norm_num [gridUnit,switchingGridScale])
  have he : 0 < e := by unfold e; positivity
  have hRosser := abs_prefixed_rosser_observed_upper_eventually w hw hSupport hr hr₂ hd hν hν'
    (lt_min hσ hδ) he (show 0 < η / 2 by positivity) hI hTypeI
  have hMass := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually recursive_grid_pair_mass_bounded
  filter_upwards [eventually_gt_atTop (1 : ℕ),hRosser,hMass] with n hn hR hM
  intro α hα P W
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  let X := ⌊2 * P⌋₊
  let A := recursiveGridPrimeWindow n u.1 u.2
  let B := recursiveGridPrimeWindow n v.1 v.2
  let U := recursiveGridPairPrefixes n u v
  let G := orderedPairWeightSum A B recursiveGridRho
  have hAprime (p : ℕ) (hp : p ∈ A) := (recursive_grid_prime_mem (zero_lt_one.trans hn') hp).1
  have hBprime (q : ℕ) (hq : q ∈ B) := (recursive_grid_prime_mem (zero_lt_one.trans hn') hq).1
  have hα' : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨(by norm_num : (1 : ℝ) ≤ 7 / 6).trans hα.1,hα.2.trans (by norm_num)⟩
  have hReq (k : ℕ) (hk : k ∈ U) : Squarefree k ∧ (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ν - δ) ∧
      ⌊(n : ℝ) ^ σ⌋₊ ≤ k.minFac ∧ ∀ p ∈ k.primeFactors, k.minFac ≤ p := by
    obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := recursive_grid_pair_prefix_budget hn' u v (recursive_grid_rosser_gap hGap hνg) k hk
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hMain := hR α hα' σ δ (min_le_left _ _) (min_le_right _ _) U Nat.minFac hReq
  change (∑ k ∈ U, weightedRoughSum W X k k.minFac) ≤
    (∑ k ∈ U, recursiveGridRho k) * (α * Real.log r * max (2 / δ) (2 / (3 * σ)) + e) + η / 2 at hMain
  have hSum : (∑ k ∈ U, weightedRoughSum W X k k.minFac) = recursiveGridObservedPairs W X A B := by
    change (∑ k ∈ (recursiveGridOrderedPairs A B).image earlyPrefixPairProduct, weightedRoughSum W X k k.minFac) = _
    rw [recursive_grid_ordered_pair_reindex hAprime hBprime]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq,hqp⟩ := Finset.mem_filter.mp hq
    rw [minFac_ordered_pair (hAprime p hp) (hBprime q hq) hqp]
  have hRootMass : (∑ k ∈ U, recursiveGridRho k) = G :=
    recursive_grid_ordered_pair_root_mass hAprime hBprime
  rw [hSum,hRootMass] at hMain
  have hG : G ∈ Icc (0 : ℝ) 1089 := hM u v hU hV hU₁ hV₁ hU₂ hV₂
  have hC : 0 ≤ α * Real.log r := mul_nonneg (zero_le_one.trans hα'.1) (Real.log_nonneg hr.le)
  have hRound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (recursive_grid_universal_pair_rounding u v hv hGap) hC) hG.1
  have hBound : (1089 : ℝ) * e ≤ η / 2 := by
    dsimp only [e]
    linarith only [hη]
  have hError : G * e ≤ η / 2 := (mul_le_mul_of_nonneg_right hG.2 he.le).trans hBound
  change _ ≤ (α * Real.log r * G) * gridUnit S (recursiveGridUniversalPairUpper u v) + η
  dsimp only [σ,δ] at hMain
  nlinarith only [hMain,hError,hRound]


set_option maxHeartbeats 2300000 in
theorem abs_recursive_grid_pair_observed_upper (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {gLo gHi ξLo : ℕ} (hg : 1 / 32 ≤ gridUnit switchingGridScale gLo) (hgg : gLo ≤ gHi)
    (u v band : SieveCell) (hU : u.1 ≤ u.2) (hV : v.1 ≤ v.2)
    (hU₁ : 1 / 32 ≤ gridUnit switchingGridScale u.1) (hV₁ : 1 / 32 ≤ gridUnit switchingGridScale v.1)
    (hU₂ : gridUnit switchingGridScale u.2 ≤ 1) (hV₂ : gridUnit switchingGridScale v.2 ≤ 1)
    (hGap : 0 < switchingGridScale / 2 - (u.2 + v.2) - 1) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      recursiveGamma α ν ∈ Icc (gridUnit switchingGridScale gLo) (gridUnit switchingGridScale gHi) →
      gridUnit switchingGridScale ξLo ≤ recursiveXi α ν →
      gridUnit switchingGridScale u.2 ≤ α - 1 + 3 / 1000 →
      recursiveLowerBand α ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      let Z := ⌊(n : ℝ) ^ recursiveGamma α ν⌋₊ + 1
      recursiveGridObservedPairs W ⌊2 * P⌋₊ (recursiveGridPrimeWindow n u.1 u.2)
        ((recursiveGridPrimeWindow n v.1 v.2).filter (fun q => Z ≤ q)) ≤
      recursiveGridThirdWeight n r α u v * gridUnit switchingGridScale (gridPairCellUpper gLo gHi ξLo u v band) + η := by
  let S := switchingGridScale
  let e := η / 2
  have he : 0 < e := by unfold e; positivity
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hHg : 1 / 32 ≤ gridUnit S gHi := hg.trans (gridUnit_mono S hgg)
  have hgLo : 0 < gLo := Nat.pos_of_ne_zero (fun h => by norm_num [h,gridUnit] at hg)
  have hUniv := abs_recursive_grid_pair_observed_universal w hw hSupport hr hr₂ hd hν.le hνg hη hI
    hTypeI u v hU hV hU₁ hV₁ hU₂ hV₂ hGap
  have hBase := hCast.eventually (abs_recursive_observed_prefixes_mass_eventually w hr hr₂ hν hν' hd he
    (by norm_num : (0 : ℝ) ≤ 1089) hI hTypeI hTypeII)
  have hMass := hCast.eventually recursive_grid_pair_mass_bounded
  have hThird : ∀ᶠ n : ℕ in atTop, gHi ≤ v.1 → ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      gridUnit S u.2 ≤ α - 1 + 3 / 1000 →
      recursiveLowerBand α ν ≤ gridUnit S band.1 →
      gridUnit S band.2 ≤ (2 - α) / 3 - 2 * ν →
      recursiveGridThirdWeight n r α u v * gridUnit S (gridThirdPrimeLower gHi v.1 u v band) - e ≤
        abs_recursiveGridObservedThird w n r α u v gHi v.1 := by
    by_cases h : gHi ≤ v.1
    · filter_upwards [abs_recursive_actual_grid_third_lower w hw hSupport hr hr₂ hd hν
        (hν'.trans (by norm_num)) he hI hTypeI hTypeII h hHg u v band le_rfl
        hU hV hU₁ hV₁ hU₂ hV₂ hGap (recursive_grid_rosser_gap hGap hνg)] with n hn _
      exact hn
    · exact Eventually.of_forall (fun _ hx => (h hx).elim)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hUniv,hBase,hMass,hThird] with n hn hUniv hBase hMass hThird
  intro α hα hγ hξ hUa hLo hHi P W Z
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  let X := ⌊2 * P⌋₊
  let A := recursiveGridPrimeWindow n u.1 u.2
  let B := recursiveGridPrimeWindow n v.1 v.2
  let B' := B.filter (fun q => Z ≤ q)
  let U := recursiveGridPairPrefixes n u v
  let G := orderedPairWeightSum A B recursiveGridRho
  let C := recursiveGridThirdWeight n r α u v
  let V := recursiveGridObservedPairs W X A B'
  let L := gridThirdPrimeLower gHi v.1 u v band
  let D := gridDivUpper S upperBuchstabGrid gLo
  let H := recursiveGridUniversalPairUpper u v
  have hW (k : ℕ) : 0 ≤ W k :=
    div_nonneg (abs_observed_tail_prime_weight_nonneg w hw (zero_lt_one.trans hn) hSupport hr P k)
      (mul_nonneg hI.le (Nat.cast_nonneg _))
  have hUbound : V ≤ C * gridUnit S H + η :=
    (recursive_grid_observed_pairs_mono W hW X A (Finset.filter_subset _ _)).trans (hUniv α hα)
  change V ≤ C * gridUnit S (if u.2 + v.2 ≤ ξLo then min H (D - L) else H) + η
  by_cases hBound : u.2 + v.2 ≤ ξLo
  · rw [if_pos hBound]
    have hG : G ∈ Icc (0 : ℝ) 1089 := hMass u v hU hV hU₁ hV₁ hU₂ hV₂
    have hC := (recursive_grid_third_weight_mem hα hr hG).1
    refine recursive_grid_tail_pair_upper_round hC hUbound ?_
    have hAprime (p : ℕ) (hp : p ∈ A) := (recursive_grid_prime_mem (zero_lt_one.trans hn') hp).1
    have hBprime (q : ℕ) (hq : q ∈ B) := (recursive_grid_prime_mem (zero_lt_one.trans hn') hq).1
    have hUdata (m : ℕ) (hm : m ∈ U) : 0 < m ∧ (m : ℝ) ≤ (n : ℝ) ^ recursiveXi α ν ∧
        m.primeFactors.card ≤ 2 ∧ ∀ p ∈ m.primeFactors, (n : ℝ) ^ (1 / 32 : ℝ) ≤ (p : ℝ) := by
      have hExp := (gridUnit_mono S hBound).trans hξ
      obtain ⟨hsf,hmB,_,hmCard,_,hmP⟩ := recursive_grid_pair_prefix_budget hn' u v hExp m hm
      refine ⟨Nat.pos_of_ne_zero hsf.ne_zero,hmB,hmCard,fun p hp => ?_⟩
      have hMin : 1 / 32 ≤ gridUnit S (min u.1 v.1) := by rw [gridUnit_min]; exact le_min hU₁ hV₁
      exact (Real.rpow_le_rpow_of_exponent_le hn'.le hMin).trans (hmP p hp)
    have hReindex : (∑ m ∈ U, recursiveGridRho m) = G := recursive_grid_ordered_pair_root_mass hAprime hBprime
    have hBase' := (hBase α hα U hUdata (hReindex.symm ▸ hG.2)).2
    change (∑ m ∈ U, weightedRoughSum W X m Z) ≤
      (5617 / 10000 : ℝ) * (α / recursiveGamma α ν * Real.log r) * (∑ m ∈ U, recursiveGridRho m) + e at hBase'
    have hPair := recursive_grid_ordered_pair_reindex hAprime hBprime (fun m => weightedRoughSum W X m Z)
    change (∑ m ∈ U, weightedRoughSum W X m Z) = _ at hPair
    rw [hReindex,hPair] at hBase'
    have hγ₀ : 0 < gridUnit S gLo := gridUnit_pos (by decide) hgLo
    have hGrid : (5617 / 10000 : ℝ) / recursiveGamma α ν ≤ gridUnit S D := by
      have hNum := (grid_division_bounds (a := upperBuchstabGrid) (by decide : 0 < S) hgLo).2
      rw [show gridUnit S upperBuchstabGrid = (5617 / 10000 : ℝ) by
        norm_num [S,switchingGridScale,upperBuchstabGrid,gridUnit]] at hNum
      exact (div_le_div_of_nonneg_left (by norm_num) hγ₀ hγ.1).trans hNum
    have hBase'' :
        (∑ p ∈ A, ∑ q ∈ B.filter (fun q => q < p), weightedRoughSum W X (p * q) Z) ≤ C * gridUnit S D + e := by
      have hr' : (5617 / 10000 : ℝ) * (α / recursiveGamma α ν * Real.log r) * G =
          C * ((5617 / 10000 : ℝ) / recursiveGamma α ν) := by unfold C recursiveGridThirdWeight G; ring
      rw [hr'] at hBase'
      exact hBase'.trans (add_le_add (mul_le_mul_of_nonneg_left hGrid hC) le_rfl)
    have hB' (q : ℕ) (hq : q ∈ B') : Z ≤ q := (Finset.mem_filter.mp hq).2
    have hSplit := recursive_grid_tail_pair_buchstab W X Z A B' hB'
    have hBaseSub : (∑ p ∈ A, ∑ q ∈ B'.filter (fun q => q < p), weightedRoughSum W X (p * q) Z) ≤
        C * gridUnit S D + e := by
      refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
        (fun _ _ _ => Finset.sum_nonneg (fun _ _ => hW _))) hBase''
      obtain ⟨hq,hqp⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ hq,hqp⟩
    have hChild : C * gridUnit S L - e ≤
        ∑ p ∈ A, ∑ q ∈ B'.filter (fun q => q < p),
          ∑ s ∈ earlyPrimeEdges Z q, weightedRoughSum W X (p * q * s) s := by
      by_cases hCut : gHi ≤ v.1
      · have htq (q : ℕ) (hq : q ∈ B) : recursivePrimeGridCut n v.1 ≤ q :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
        have hCutZ : Z ≤ recursivePrimeGridCut n gHi :=
          Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn'.le hγ.2))
        have hZq (q : ℕ) (hq : q ∈ B) : Z ≤ q := hCutZ.trans
          ((Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn'.le
            (gridUnit_mono S hCut)))).trans (htq q hq))
        have heq : B' = B := Finset.filter_eq_self.mpr hZq
        rw [heq]
        exact (hThird hCut α hα hUa hLo hHi).trans (recursive_grid_tail_descendants_subset A B htq hCutZ W hW X)
      · have hZero : L = 0 := by unfold L gridThirdPrimeLower; rw [if_pos (le_of_not_ge hCut)]
        have hz : gridUnit S L = 0 := by simp [hZero,gridUnit]
        rw [hz,mul_zero,zero_sub]
        exact (neg_nonpos.mpr he.le).trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW _)
    have hTwo : 2 * e = η := by unfold e; ring
    change _ = V + _ at hSplit
    nlinarith only [hSplit,hBaseSub,hChild,hTwo]
  · simpa only [if_neg hBound] using hUbound


set_option maxHeartbeats 2050000 in
theorem abs_recursive_grid_tail_child_observed_upper (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {gLo gHi ξLo : ℕ} (hg : 1 / 32 ≤ gridUnit switchingGridScale gLo) (hgg : gLo ≤ gHi)
    (u v band : SieveCell) (hU : u.1 ≤ u.2) (hV : v.1 ≤ v.2) (hRat : v.2 ≤ 9 * v.1)
    (hU₁ : 1 / 32 ≤ gridUnit switchingGridScale u.1) (hV₁ : 1 / 32 ≤ gridUnit switchingGridScale v.1)
    (hU₂ : gridUnit switchingGridScale u.2 ≤ 1) (hV₂ : gridUnit switchingGridScale v.2 ≤ 1)
    (hGap : 0 < switchingGridScale / 2 - (u.2 + v.2) - 1) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      recursiveGamma α ν ∈ Icc (gridUnit switchingGridScale gLo) (gridUnit switchingGridScale gHi) →
      gridUnit switchingGridScale ξLo ≤ recursiveXi α ν →
      gridUnit switchingGridScale u.2 ≤ α - 1 + 3 / 1000 →
      recursiveLowerBand α ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      let Z := ⌊(n : ℝ) ^ recursiveGamma α ν⌋₊ + 1
      recursiveGridObservedPairs W ⌊2 * P⌋₊ (recursiveGridPrimeWindow n u.1 u.2)
        ((recursiveGridPrimeWindow n v.1 v.2).filter (fun q => Z ≤ q)) ≤
      (α * Real.log r * (∑ p ∈ recursiveGridPrimeWindow n u.1 u.2, recursiveGridRho p)) *
        gridUnit switchingGridScale (gridMulUpper switchingGridScale (gridPairCellUpper gLo gHi ξLo u v band)
          (gridLogBracket v.1 v.2 0).2) + η := by
  let S := switchingGridScale
  let a := gridPairCellUpper gLo gHi ξLo u v band
  let b := (gridLogBracket v.1 v.2 0).2
  let K := (5 / 4 : ℝ) * Real.log r * 33 * gridUnit S a
  let e := η / (K + 1)
  have hS : 0 < S := by decide
  have hv : 0 < v.1 := Nat.pos_of_ne_zero (fun h => by norm_num [h,gridUnit] at hV₁)
  have hK : 0 ≤ K := by
    have hLogR := Real.log_nonneg hr.le
    have hUnit := gridUnit_nonneg S a
    unfold K
    positivity
  have he : 0 < e := div_pos hη (by positivity)
  have hPair := abs_recursive_grid_pair_observed_upper w hw hSupport hr hr₂ hd hν hν' hνg he hI hTypeI hTypeII
    (ξLo := ξLo) hg hgg u v band hU hV hU₁ hV₁ hU₂ hV₂ hGap
  have hLog := (grid_logarithm_bracket_correct hv hV 0 (grid_ratio_small_of_le_nine hv hV hRat)).2
  let hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hPair,hCast.eventually recursive_grid_prime_mass_bounded,
    hCast.eventually (recursive_exponent_root_mass_uniform he)] with n hPair hMass hApprox
  intro α hα hγ hξ hUa hLo hHi P W Z
  let A := recursiveGridPrimeWindow n u.1 u.2
  let B := recursiveGridPrimeWindow n v.1 v.2
  let G := ∑ p ∈ A, recursiveGridRho p
  let H := ∑ q ∈ B, recursiveGridRho q
  let C := α * Real.log r
  let F := recursiveGridObservedPairs W ⌊2 * P⌋₊ A (B.filter (fun q => Z ≤ q))
  have hf (p : ℕ) : 0 ≤ recursiveGridRho p := by unfold recursiveGridRho; positivity
  have hG₀ : 0 ≤ G := Finset.sum_nonneg (fun p _ => hf p)
  have hH₀ : 0 ≤ H := Finset.sum_nonneg (fun q _ => hf q)
  have hC₀ : 0 ≤ C := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans hα.1) (Real.log_nonneg hr.le)
  have hC₁ : C ≤ (5 / 4 : ℝ) * Real.log r :=
    mul_le_mul_of_nonneg_right (hα.2.trans (by norm_num)) (Real.log_nonneg hr.le)
  have hG₁ : G ≤ 33 := hMass u.1 u.2 hU hU₁ hU₂
  have hK₁ : C * G * gridUnit S a ≤ K := mul_le_mul_of_nonneg_right
    (mul_le_mul hC₁ hG₁ hG₀ (by exact mul_nonneg (by norm_num) (Real.log_nonneg hr.le)))
    (gridUnit_nonneg S a)
  have hA := hPair α hα hγ hξ hUa hLo hHi
  have hProd := ordered_pair_weight_sum_le_product A B recursiveGridRho hf
  change F ≤ C * orderedPairWeightSum A B recursiveGridRho * gridUnit S a + e at hA
  have hF : F ≤ C * (G * H) * gridUnit S a + e :=
    hA.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProd hC₀)
      (gridUnit_nonneg S a)) le_rfl)
  have hLog' := (abs_le.mp (hApprox (gridUnit S v.1) (gridUnit S v.2) hV₁ (gridUnit_mono S hV))).2
  change H - Real.log (gridUnit S v.2 / gridUnit S v.1) ≤ e at hLog'
  have hLv := gridUnit_pos hS hv
  have hRv := gridUnit_pos hS (hv.trans_le hV)
  have hLogBound : Real.log (gridUnit S v.2 / gridUnit S v.1) ≤ gridUnit S b := by
    have he : (∫ t in gridUnit S v.1..gridUnit S v.2, 1 / t) =
        Real.log (gridUnit S v.2 / gridUnit S v.1) := by
      simpa only [one_div] using integral_inv_of_pos hLv hRv
    exact he.symm.trans_le hLog
  have hH : H ≤ gridUnit S b + e := by linarith only [hLogBound,hLog']
  have h := recursive_grid_tail_child_round hS hC₀ hG₀ hH₀ he.le hH hK₁ hF
  have heq : (K + 1) * e = η := by unfold e; field_simp [show K + 1 ≠ 0 by positivity]
  rwa [heq] at h


set_option maxHeartbeats 2600000 in
theorem abs_recursive_grid_tail_cell_observed_lower (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {gLo gHi τHi aLo ξLo i : ℕ} (hg : 1 / 32 ≤ gridUnit switchingGridScale gLo)
    (hgg : gLo ≤ gHi) (hgτ : gLo ≤ τHi) (hτa : τHi ≤ aLo) (hi : i < 48)
    (hRat : aLo ≤ 9 * gLo) (hA : gridUnit switchingGridScale aLo ≤ 1)
    (hGap : 0 < switchingGridScale / 2 - (aLo + aLo) - 1) (band : SieveCell) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      recursiveGamma α ν ∈ Icc (gridUnit switchingGridScale gLo) (gridUnit switchingGridScale gHi) →
      recursiveTau α ν ≤ gridUnit switchingGridScale τHi →
      gridUnit switchingGridScale aLo ≤ recursiveLowerBand α ν →
      gridUnit switchingGridScale ξLo ≤ recursiveXi α ν →
      recursiveLowerBand α ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      let u := switchingGridCell τHi aLo 48 i
      (α * Real.log r) * gridUnit switchingGridScale (gridTailCellLower gLo gHi τHi aLo ξLo band i) - η ≤
        recursiveGridPrimeSum n (fun p => weightedRoughSum W ⌊2 * P⌋₊ p p) u.1 u.2 := by
  let S := switchingGridScale
  let u := switchingGridCell τHi aLo 48 i
  let v j := switchingGridCell gLo u.2 48 j
  let e := η / 4
  let f := η / (4 * 48)
  let base := gridDivLower S lowerBuchstabGrid gHi
  let child := gridUpperTailChildren gLo gHi ξLo u band
  let cMax := (5 / 4 : ℝ) * Real.log r
  have hS : 0 < S := by decide
  have he : 0 < e := by unfold e; positivity
  have hf : 0 < f := by unfold f; positivity
  have hcm : 0 ≤ cMax := mul_nonneg (by norm_num) (Real.log_nonneg hr.le)
  have hg₀ : 0 < gLo := Nat.pos_of_ne_zero (fun h => by norm_num [h,gridUnit] at hg)
  have hgHi : 0 < gHi := hg₀.trans_le hgg
  have hU : u.1 ≤ u.2 := gridEndpoint_mono _ _ _ (Nat.le_succ i)
  have hU₀ : τHi ≤ u.1 := by
    change τHi ≤ τHi + (aLo - τHi) * i / 48
    exact Nat.le_add_right _ _
  have hU₂ : u.2 ≤ aLo := by
    have h := gridEndpoint_mono τHi aLo 48 (Nat.succ_le_of_lt hi)
    exact h.trans_eq (by simp [gridEndpoint,Nat.add_sub_of_le hτa])
  have hgu : gLo ≤ u.2 := hgτ.trans (hU₀.trans hU)
  have hUR := (gridUnit_mono S hU₂).trans hA
  have hUL := hg.trans (gridUnit_mono S (hgτ.trans hU₀))
  have hv₀ (j : ℕ) : gLo ≤ (v j).1 := by
    change gLo ≤ gLo + (u.2 - gLo) * j / 48
    exact Nat.le_add_right _ _
  have hv₂ (j : ℕ) (hj : j < 48) : (v j).2 ≤ u.2 := by
    have h := gridEndpoint_mono gLo u.2 48 (Nat.succ_le_of_lt hj)
    exact h.trans_eq (by simp [gridEndpoint,Nat.add_sub_of_le hgu])
  have hChildMax : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range 48, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      recursiveGamma α ν ∈ Icc (gridUnit S gLo) (gridUnit S gHi) →
      gridUnit S u.2 ≤ α - 1 + 3 / 1000 →
      gridUnit S ξLo ≤ recursiveXi α ν →
      recursiveLowerBand α ν ≤ gridUnit S band.1 →
      gridUnit S band.2 ≤ (2 - α) / 3 - 2 * ν →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      let Z := ⌊(n : ℝ) ^ recursiveGamma α ν⌋₊ + 1
      recursiveGridObservedPairs W ⌊2 * P⌋₊ (recursiveGridPrimeWindow n u.1 u.2)
        ((recursiveGridPrimeWindow n (v j).1 (v j).2).filter (fun q => Z ≤ q)) ≤
      (α * Real.log r * (∑ p ∈ recursiveGridPrimeWindow n u.1 u.2, recursiveGridRho p)) *
        gridUnit S (gridUpperTailChild gLo gHi ξLo u band j) + f := by
    refine (eventually_all_finset (Finset.range 48)).2 (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have hv' : (v j).1 ≤ (v j).2 := gridEndpoint_mono _ _ _ (Nat.le_succ j)
    have hVR := (gridUnit_mono S (hv₂ j hj')).trans hUR
    have hVL := hg.trans (gridUnit_mono S (hv₀ j))
    have hrv := (hv₂ j hj').trans (hU₂.trans (hRat.trans (Nat.mul_le_mul_left _ (hv₀ j))))
    have hG : 0 < S / 2 - (u.2 + (v j).2) - 1 := by
      have h := Nat.add_le_add hU₂ ((hv₂ j hj').trans hU₂)
      omega
    have h := abs_recursive_grid_tail_child_observed_upper w hw hSupport hr hr₂ hd hν hν' hνg hf hI hTypeI
      hTypeII (ξLo := ξLo) hg hgg u (v j) band hU hv' hrv hUL hVL hUR hVR hG
    exact h.mono fun n hn α hα hγ hUa hξ hLo hHi => hn α hα hγ hξ hUa hLo hHi
  let hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hBase := hCast.eventually (abs_recursive_observed_prefixes_mass_eventually w hr hr₂ hν hν' hd he
    (by norm_num : (0 : ℝ) ≤ 33) hI hTypeI hTypeII)
  have hMass' := recursive_grid_mul_loss (F := gridUnit S (gridLogarithmicMassLower S u.1 u.2))
    hcm (gridUnit_nonneg S (base - child)) (show 0 < η / 2 by positivity)
  let ε := (η / 2) / ((cMax + 1) * (gridUnit S (base - child) + 1))
  have hLog := grid_logarithmic_mass_lower hS (hg₀.trans_le (hgτ.trans hU₀)) hU
  filter_upwards [eventually_gt_atTop (1 : ℕ),hChildMax,hBase,hCast.eventually recursive_grid_prime_mass_bounded,
    hCast.eventually (recursive_exponent_root_mass_uniform hMass'.1)] with n hn hChild hBase hMass hLogApprox
  intro α hα hγ hτ hA' hξ hLo hHi P W u'
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  let X := ⌊2 * P⌋₊
  let Z := ⌊(n : ℝ) ^ recursiveGamma α ν⌋₊ + 1
  let I := recursiveGridPrimeWindow n u.1 u.2
  let G := ∑ p ∈ I, recursiveGridRho p
  let C := α * Real.log r
  let A := ∑ p ∈ I, weightedRoughSum W X p p
  have hW (k : ℕ) : 0 ≤ W k :=
    div_nonneg (abs_observed_tail_prime_weight_nonneg w hw (zero_lt_one.trans hn) hSupport hr P k)
      (mul_nonneg hI.le (Nat.cast_nonneg _))
  have hG₀ : 0 ≤ G := Finset.sum_nonneg (fun _ _ => by unfold recursiveGridRho; positivity)
  have hC : C ∈ Icc (0 : ℝ) cMax :=
    ⟨mul_nonneg ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans hα.1) (Real.log_nonneg hr.le),
      mul_le_mul_of_nonneg_right (hα.2.trans (by norm_num)) (Real.log_nonneg hr.le)⟩
  have hνI : ν ∈ Icc (0 : ℝ) (1 / 1000) := ⟨hν.le,hν'⟩
  have hAξ := (recursive_fixed_interval_scales hα hνI).2.2.2.2.2.2.2.2.2
  have hγτ := (recursive_fixed_interval_scales hα hνI).2.2.1
  have hUI : gridUnit S u.2 ≤ recursiveLowerBand α ν := (gridUnit_mono S hU₂).trans hA'
  have hUa : gridUnit S u.2 ≤ α - 1 + 3 / 1000 := by
    apply hUI.trans
    unfold recursiveLowerBand
    linarith only [hν']
  have hZ (p : ℕ) (hp : p ∈ I) : Z ≤ p := by
    have he : recursiveGamma α ν ≤ gridUnit S u.1 :=
      hγτ.trans (hτ.trans (gridUnit_mono S hU₀))
    exact (Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn'.le he))).trans
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have hI' (p : ℕ) (hp : p ∈ I) : 0 < p ∧ (p : ℝ) ≤ (n : ℝ) ^ recursiveXi α ν ∧
      p.primeFactors.card ≤ 2 ∧ ∀ q ∈ p.primeFactors, (n : ℝ) ^ (1 / 32 : ℝ) ≤ (q : ℝ) := by
    obtain ⟨hpP,hpL,hpU⟩ := recursive_grid_prime_mem (zero_lt_one.trans hn') hp
    refine ⟨hpP.pos,hpU.trans (Real.rpow_le_rpow_of_exponent_le hn'.le (hUI.trans hAξ)),?_,?_⟩
    · simp [hpP.primeFactors]
    · intro q hq
      rw [hpP.primeFactors,Finset.mem_singleton] at hq
      exact hq.symm ▸ (Real.rpow_le_rpow_of_exponent_le hn'.le hUL).trans hpL.le
  have hB := (hBase α hα I hI' (hMass u.1 u.2 hU hUL hUR)).1
  change (5607 / 10000 : ℝ) * (α / recursiveGamma α ν * Real.log r) * G - e ≤
    ∑ p ∈ I, weightedRoughSum W X p Z at hB
  have hBaseNum : gridUnit S base ≤ (5607 / 10000 : ℝ) / recursiveGamma α ν := by
    have h := (grid_division_bounds (a := lowerBuchstabGrid) hS hgHi).1
    rw [show gridUnit S lowerBuchstabGrid = (5607 / 10000 : ℝ) by
      norm_num [S,gridUnit,switchingGridScale,lowerBuchstabGrid]] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) ((gridUnit_pos hS hg₀).trans_le hγ.1) hγ.2)
  have hBN := mul_le_mul_of_nonneg_left hBaseNum (mul_nonneg hC.1 hG₀)
  have hBfinal : C * G * gridUnit S base - e ≤ ∑ p ∈ I, weightedRoughSum W X p Z := by
    calc
      _ ≤ C * G * ((5607 / 10000 : ℝ) / recursiveGamma α ν) - e := sub_le_sub_right hBN e
      _ = (5607 / 10000 : ℝ) * (α / recursiveGamma α ν * Real.log r) * G - e := by unfold C; ring
      _ ≤ _ := hB
  have hShiftZ : recursivePrimeGridCut n gLo ≤ Z :=
    Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn'.le hγ.1))
  have hRows := recursive_grid_partition_clipped_pairs hn'.le hgu (by decide : 0 < 48) hShiftZ I
    (fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2) W hW X
  have hAll := Finset.sum_le_sum (fun j hj => hChild j hj α hα hγ hUa hξ hLo hHi)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_ofNat,← grid_unit_list_sum] at hAll
  have hErr : 48 * f = e := by unfold f e; ring
  have hD : (∑ p ∈ I, ∑ q ∈ earlyPrimeEdges Z p, weightedRoughSum W X (p * q) q) ≤
      C * G * gridUnit S child + e := by
    rw [← hErr]
    exact hRows.trans hAll
  have hSum := Finset.sum_congr (s₁ := I) rfl (fun p hp => weightedRoughSum_buchstab W X p (hZ p hp))
  simp only [Finset.sum_add_distrib] at hSum
  change (∑ p ∈ I, weightedRoughSum W X p Z) =
    A + (∑ p ∈ I, ∑ q ∈ earlyPrimeEdges Z p, weightedRoughSum W X (p * q) q) at hSum
  have hA₀ : 0 ≤ A := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hW _))
  have hTwo : 2 * e = η / 2 := by unfold e; ring
  have hFinal : C * G * gridUnit S (base - child) - η / 2 ≤ A := by
    apply recursive_grid_tail_positive_round (mul_nonneg hC.1 hG₀) (by positivity) hA₀
    nlinarith only [hSum,hBfinal,hD,hTwo]
  have hMassLo := (abs_le.mp (hLogApprox (gridUnit S u.1) (gridUnit S u.2) hUL (gridUnit_mono S hU))).1
  change -ε ≤ G - Real.log (gridUnit S u.2 / gridUnit S u.1) at hMassLo
  have hLu := gridUnit_pos hS (hg₀.trans_le (hgτ.trans hU₀))
  have hRu := hLu.trans_le (gridUnit_mono S hU)
  have hLogBound : gridUnit S (gridLogarithmicMassLower S u.1 u.2) ≤
      Real.log (gridUnit S u.2 / gridUnit S u.1) := by
    simpa only [one_div, integral_inv_of_pos hLu hRu] using hLog
  have hGL : gridUnit S (gridLogarithmicMassLower S u.1 u.2) - ε ≤ G := by
    linarith only [hLogBound,hMassLo]
  have hMul := hMass'.2 C hC G hGL
  have hNum := mul_le_mul_of_nonneg_left
    (grid_multiplication_bounds hS (gridLogarithmicMassLower S u.1 u.2) (base - child)).1 hC.1
  change C * gridUnit S (gridMulLower S (gridLogarithmicMassLower S u.1 u.2) (base - child)) - η ≤ A
  nlinarith only [hNum,hMul,hFinal]


set_option maxHeartbeats 1900000 in
theorem abs_recursive_grid_tail_observed_lower (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : ν ≤ gridUnit switchingGridScale 1) (hη : 0 < η)
    (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {gLo gHi τHi aLo ξLo : ℕ} (hg : 1 / 32 ≤ gridUnit switchingGridScale gLo)
    (hgg : gLo ≤ gHi) (hgτ : gLo ≤ τHi)
    (hRat : aLo ≤ 9 * gLo) (hA : gridUnit switchingGridScale aLo ≤ 1)
    (hGap : 0 < switchingGridScale / 2 - (aLo + aLo) - 1) (band : SieveCell) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
      recursiveGamma α ν ∈ Icc (gridUnit switchingGridScale gLo) (gridUnit switchingGridScale gHi) →
      recursiveTau α ν ≤ gridUnit switchingGridScale τHi →
      gridUnit switchingGridScale aLo ≤ recursiveLowerBand α ν →
      gridUnit switchingGridScale ξLo ≤ recursiveXi α ν →
      recursiveLowerBand α ν ≤ gridUnit switchingGridScale band.1 →
      gridUnit switchingGridScale band.2 ≤ (2 - α) / 3 - 2 * ν →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      let Z := ⌊(n : ℝ) ^ recursiveTau α ν⌋₊ + 1
      let Z' := ⌊(n : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      (α * Real.log r) * gridUnit switchingGridScale (gridTailIntegralLower gLo gHi τHi aLo ξLo band) - η ≤
        ∑ p ∈ earlyPrimeEdges Z Z', weightedRoughSum W ⌊2 * P⌋₊ p p := by
  let S := switchingGridScale
  let e := η / 48
  have he : 0 < e := by unfold e; positivity
  have hCells : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range 48, τHi ≤ aLo →
      ∀ α ∈ Icc (7 / 6 : ℝ) (61 / 50),
        recursiveGamma α ν ∈ Icc (gridUnit S gLo) (gridUnit S gHi) →
        recursiveTau α ν ≤ gridUnit S τHi →
        gridUnit S aLo ≤ recursiveLowerBand α ν →
        gridUnit S ξLo ≤ recursiveXi α ν →
        recursiveLowerBand α ν ≤ gridUnit S band.1 →
        gridUnit S band.2 ≤ (2 - α) / 3 - 2 * ν →
        let P := (n : ℝ) ^ α
        let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
        let u := switchingGridCell τHi aLo 48 i
        (α * Real.log r) * gridUnit S (gridTailCellLower gLo gHi τHi aLo ξLo band i) - e ≤
        recursiveGridPrimeSum n (fun p => weightedRoughSum W ⌊2 * P⌋₊ p p) u.1 u.2 := by
    refine (eventually_all_finset (Finset.range 48)).2 (fun i hi => ?_)
    by_cases h : τHi ≤ aLo
    · exact (abs_recursive_grid_tail_cell_observed_lower w hw hSupport hr hr₂ hd hν hν' hνg he hI
        hTypeI hTypeII hg hgg hgτ h (Finset.mem_range.mp hi) hRat hA hGap band).mono (fun _ hn _ => hn)
    · exact Eventually.of_forall (fun _ ht => (h ht).elim)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hCells] with n hn hCell
  intro α hα hγ hτ hEnd hξ hLo hHi P W Z Z'
  have hW (k : ℕ) : 0 ≤ W k :=
    div_nonneg (abs_observed_tail_prime_weight_nonneg w hw (zero_lt_one.trans hn) hSupport hr P k)
      (mul_nonneg hI.le (Nat.cast_nonneg _))
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  by_cases h : aLo ≤ τHi
  · have hz : gridUnit S (gridTailIntegralLower gLo gHi τHi aLo ξLo band) = 0 := by
      rw [gridTailIntegralLower,if_pos h]
      simp [gridUnit]
    rw [hz,mul_zero,zero_sub]
    exact (neg_nonpos.mpr hη.le).trans (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hW _)))
  · have ht := (lt_of_not_ge h).le
    let X := ⌊2 * P⌋₊
    let F p := weightedRoughSum W X p p
    have hPart := recursive_prime_grid_sum_cells hn'.le ht (by decide : 0 < 48) F
    have hS := Finset.sum_le_sum (fun i hi => hCell i hi ht α hα hγ hτ hEnd hξ hLo hHi)
    change _ ≤ ∑ i ∈ Finset.range 48, recursiveGridPrimeSum n F
      (gridEndpoint τHi aLo 48 i) (gridEndpoint τHi aLo 48 (i + 1)) at hS
    have heq : (∑ i ∈ Finset.range 48, e) = η := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
      unfold e
      ring
    rw [hPart,Finset.sum_sub_distrib,← Finset.mul_sum,heq,← grid_unit_list_sum] at hS
    rw [gridTailIntegralLower,if_neg h]
    refine hS.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg (fun _ _ => hW _)))
    intro p hp
    obtain ⟨hp,hP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_Ico.mp hp
    have hZ : Z ≤ recursivePrimeGridCut n τHi :=
      Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn'.le hτ))
    have hZ' : recursivePrimeGridCut n aLo ≤ Z' :=
      Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn'.le hEnd))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hZ.trans hp₁,hp₂.trans_le hZ'⟩,hP⟩


set_option maxHeartbeats 2700000 in
theorem abs_recursive_grid_observed_window_saving (w : AbsCountFamily) (hw : True)
    (hSupport : True)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : 4 * ν ≤ gridUnit switchingGridScale 1)
    (hη : 0 < η) (hI : 0 < w.mass)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {i : ℕ} (hi : i < 256) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (recursiveGridLeft i) (recursiveGridRight i),
      0 < recursiveGridCellSaving i →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w n r P k / (w.mass * n)
      let Z := ⌊(n : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤ (4 * α - gridUnit switchingGridScale (recursiveGridCellSaving i)) *
        Real.log r + η := by
  let S := switchingGridScale
  let g := recursiveGridCell i
  let e := η / 3
  let A := gridUnit S (gridTripleIntegralLower g.gammaHigh g.tauLow g.band)
  let T := gridUnit S (gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band)
  have hS : 0 < S := by decide
  have he : 0 < e := by unfold e; positivity
  have hνu : ν ≤ gridUnit S 1 := by linarith only [hνg,hν]
  obtain ⟨hg₀,hg₁,hgt,hgτ,hRat₀,hRat₁,hGap₀,hGap₁,hRatT⟩ := recursive_grid_parameter_checks ⟨i,hi⟩
  obtain ⟨hGLN,hGG,hTLN,hTopN⟩ := recursive_observed_grid_parameter_checks ⟨i,hi⟩
  have hGL : 1 / 32 ≤ gridUnit S g.gammaLow := by
    have h := gridUnit_mono S hGLN
    norm_num [S,gridUnit,switchingGridScale] at h ⊢
    exact h
  have hGH : 1 / 32 ≤ gridUnit S g.gammaHigh := hGL.trans (gridUnit_mono S hGG)
  have hTL : gridUnit S g.tauLow ≤ 1 / 6 := by
    have h := gridUnit_mono S hTLN
    rw [grid_unit_nat_mul,Nat.cast_ofNat,gridUnit_one hS] at h
    linarith only [h]
  have hAL : gridUnit S g.aLow ≤ 1 := (gridUnit_mono S hTopN).trans_eq (gridUnit_one hS)
  have hThree := abs_recursive_grid_triple_observed_lower w hw hSupport hr hr₂ hd hν (hν'.trans (by norm_num)) hνu he hI
    hTypeI hTypeII hgt hGH hTL hGap₀ g.band
  have hTail := abs_recursive_grid_tail_observed_lower w hw hSupport hr hr₂ hd hν hν' hνu he hI hTypeI hTypeII
    (ξLo := g.xiLow) hGL hGG hgτ hRatT hAL hGap₁ g.band
  have hBase := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (abs_recursive_fixed_bases_observed_eventually w hr hr₂ hν hν' hd he hI hTypeI hTypeII)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hThree,hTail,hBase] with n hn hThree hTail hBase
  intro α hα hs P W Z
  have hx : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hαL,hαU,hγL,hγU,hτL,hτU,hEnd,hξ,hLo,hHi⟩ := recursive_grid_cell_affine_bounds hi hα hν.le hνg
  have hα₀ : α ∈ Icc (7 / 6 : ℝ) (61 / 50) := by
    constructor
    · have h := hα.1
      dsimp only [recursiveGridLeft] at h
      push_cast at h
      linarith only [h,(show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i)]
    · have h := hα.2
      dsimp only [recursiveGridRight] at h
      push_cast at h
      have hI : (i : ℝ) ≤ 255 := by exact_mod_cast (show i ≤ 255 by omega)
      linarith only [h,hI]
  let γ := recursiveGamma α ν
  let τ := recursiveTau α ν
  let a := recursiveLowerBand α ν
  let Z₀ := ⌊(n : ℝ) ^ γ⌋₊ + 1
  let Zτ := ⌊(n : ℝ) ^ τ⌋₊ + 1
  let X := ⌊2 * P⌋₊
  let B := α / γ * recursiveBasePolynomial (Real.log (τ / γ))
  have hΓ : γ ∈ Icc (gridUnit S g.gammaLow) (gridUnit S g.gammaHigh) := ⟨hγL,hγU⟩
  have hΤ : τ ∈ Icc (gridUnit S g.tauLow) (gridUnit S g.tauHigh) := ⟨hτL,hτU⟩
  have hEnd' : gridUnit S g.aLow ≤ a := by unfold a recursiveLowerBand; linarith only [hEnd,hν]
  have hW (k : ℕ) : 0 ≤ W k :=
    div_nonneg (abs_observed_tail_prime_weight_nonneg w hw (zero_lt_one.trans hn) hSupport hr P k)
      (mul_nonneg hI.le (Nat.cast_nonneg _))
  have hLowerT := hTail α hα₀ hΓ hΤ.2 hEnd' hξ hLo hHi
  have hCut₀ : Z₀ ≤ recursivePrimeGridCut n g.gammaHigh :=
    Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hΓ.2))
  have hCutτ : recursivePrimeGridCut n g.tauLow ≤ Zτ :=
    Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hΤ.1))
  have hLowerA := (hThree α hα₀ hLo hHi).trans
    (recursive_grid_triple_descendant_enlargement W hW X Z₀ Zτ _ _ hCut₀ hCutτ)
  have hBvalid := grid_base_coefficient_upper_valid g hg₀ hg₁ hgt hgτ hRat₀ hRat₁ hαU hΓ hΤ
  have hSave := grid_recursive_saving_of_components i hαL (le_rfl : A ≤ A) (le_rfl : T ≤ T) hBvalid
  change gridUnit S (recursiveGridCellSaving i) ≤ max 0 (4 * α + α * (A + T) - B) at hSave
  have hPos : 0 < gridUnit S (recursiveGridCellSaving i) := gridUnit_pos hS hs
  have hBudget : gridUnit S (recursiveGridCellSaving i) ≤ 4 * α + α * (A + T) - B := by
    rcases le_total (4 * α + α * (A + T) - B) 0 with h | h
    · rw [max_eq_left h] at hSave
      exact False.elim (hPos.not_ge hSave)
    · simpa only [max_eq_right h] using hSave
  have hαsc := recursive_fixed_interval_scales hα₀ (show ν ∈ Icc (0 : ℝ) (1 / 1000) from ⟨hν.le,hν'⟩)
  have hz₀ : Z₀ ≤ Zτ := Nat.succ_le_succ
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hαsc.2.2.1))
  have hzτ : Zτ ≤ Z := Nat.succ_le_succ
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hαsc.2.2.2.2.2.1))
  let C₀ := weightedRoughSum W X 1 Z₀
  let C₁ := earlyOneFixed W X Z₀ Zτ
  let C₂ := earlyTwoFixed W X Z₀ Zτ
  have hLedger := weightedRoughSum_recursive_budget W hW X 1 hz₀ hzτ (le_refl Z) (le_refl Z)
    C₀ C₁ C₂ ((α * Real.log r) * A - e) ((α * Real.log r) * T - e) 0
    le_rfl (by simp only [C₁,earlyOneFixed,earlyPrimeEdges,one_mul,le_refl])
    (by simp only [C₂,earlyTwoFixed,earlyPrimeEdges,one_mul,le_refl])
    (by simpa only [A,earlyPrimeEdges,one_mul] using hLowerA)
    (by simpa only [T,earlyPrimeEdges,one_mul] using hLowerT) (by simp)
  have hB := (hBase α hα₀).1
  change C₀ - C₁ + C₂ ≤ α / γ * Real.log r * recursiveBasePolynomial (Real.log (τ / γ)) + e at hB
  have hC : C₀ - C₁ + C₂ ≤ B * Real.log r + e := by unfold B; nlinarith only [hB]
  have hL := mul_le_mul_of_nonneg_right hBudget (Real.log_nonneg hr.le)
  have hE : 3 * e = η := by unfold e; ring
  nlinarith only [hLedger,hL,hC,hE]


noncomputable def abs_sixthBranchObservedBlock (w : AbsCountFamily) (x r ν : ℝ) (j : ℕ) : ℝ :=
  let α := (j : ℝ) * (Real.log r / Real.log x)
  let P := r ^ j
  let a := fun k => fsixWindowWeight r P k * w.val x k
  ∑ p ∈ (Finset.Ioc ⌊x ^ (α - 1 + 3 * ν)⌋₊ ⌊x ^ ((2 - α) / 3 - 2 * ν)⌋₊).filter Nat.Prime,
    weightedRoughSum a ⌊2 * P⌋₊ p p

set_option maxHeartbeats 900000 in


theorem abs_sixth_branch_geometric_sum_of_source_typeII (w : AbsCountFamily)
    (hw : True) (hI : 0 < w.mass)
    {r ν d : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (10 : ℝ) ^ 20) (hd : 0 < d)
    (hType : ∀ᶠ x : ℝ in atTop,
      abs_SixthBranchTypeII w x (w.mass * x) ν (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop,
      (5979 : ℝ) / 100000 * (w.mass * x * Real.log x) ≤
        ∑ j ∈ logarithmicBlockIndices (7 / 6) (5 / 4) (Real.log r / Real.log x),
          abs_sixthBranchObservedBlock w x r ν j := by
  let I := w.mass
  let c : ℝ := 5607 / 10000
  let loss : ℝ := 1 / 10 ^ 7
  let ε := c * loss
  let η := I / 10 ^ 7
  let δ (x : ℝ) := Real.log r / Real.log x
  let J (x : ℝ) := logarithmicBlockIndices (7 / 6) (5 / 4) (δ x)
  have hε : 0 < ε := by norm_num [ε, c, loss]
  have hε' : ε ≤ 5607 / 10000 := by norm_num [ε, c, loss]
  have hη : 0 < η := div_pos hI (by norm_num)
  have hνsmall : ν ≤ 1 / 100 := hν'.trans (by norm_num)
  obtain ⟨C, hC, hLocal⟩ := abs_f_six_actual_window_eventually_lower_of_source_typeII
    w hw hI hr hr₂ hν hνsmall hε hε' hd hType
  let err (x : ℝ) := I * C / Real.log x + x ^ (-d / 2)
  let E (x : ℝ) (_ : ℕ) := I * x * C / Real.log x + x ^ (1 - d / 2)
  have hE {x : ℝ} (hx : 1 < x) (j : ℕ) : E x j = x * err x := by
    have hx₀ := zero_lt_one.trans hx
    have hp : x ^ (1 - d / 2) = x * x ^ (-d / 2) := by
      rw [show 1 - d / 2 = 1 + (-d / 2) by ring, Real.rpow_add hx₀, Real.rpow_one]
    rw [show E x j = I * x * C / Real.log x + x ^ (1 - d / 2) by rfl, hp]
    unfold err
    ring
  have hErr : Tendsto err atTop (nhds 0) := by
    have hp : Tendsto (fun x : ℝ => x ^ (-d / 2)) atTop (nhds 0) := by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (half_pos hd)
    simpa only [zero_add] using (Real.tendsto_log_atTop.const_div_atTop (I * C)).add hp
  have hSmall := normalized_log_block_error_eventually_small
    (show (0 : ℝ) ≤ 7 / 6 by norm_num) (show (7 / 6 : ℝ) ≤ 5 / 4 by norm_num)
    hr hη err hErr E (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx j _
      rw [hE hx j, abs_of_nonneg]
      exact mul_nonneg (zero_lt_one.trans hx).le
        (add_nonneg (div_nonneg (mul_nonneg hI.le hC) (Real.log_pos hx).le)
          (Real.rpow_nonneg (zero_lt_one.trans hx).le _)))
  have hδ := (Real.tendsto_log_atTop.const_div_atTop (Real.log r)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hδ, hLocal, hSmall] with x hx hδsmall hLocalx hSmallx
  let Xb := I * x
  have hx₀ := zero_lt_one.trans hx
  have hxL := Real.log_pos hx
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hδ₀ : 0 < δ x := div_pos (Real.log_pos hr) hxL
  have hδL : δ x * Real.log x = Real.log r := div_mul_cancel₀ _ hxL.ne'
  have hsum : (597902 : ℝ) / 10000000 <
      ∑ j ∈ J x, fSixShiftedLower ν ((j : ℝ) * δ x) * δ x :=
    f_six_shifted_logarithmic_blocks_lower hδ₀ hδsmall.le hν.le hν'
  have hpre (j : ℕ) (hj : j ∈ J x) :
      (1 - loss) * (Xb * Real.log x) * (fSixShiftedLower ν ((j : ℝ) * δ x) * δ x) - E x j ≤
        abs_sixthBranchObservedBlock w x r ν j := by
    let α := (j : ℝ) * δ x
    let l := α - 1 + 3 * ν
    let u := (2 - α) / 3 - 2 * ν
    let a := fun k => fsixWindowWeight r (r ^ j) k * w.val x k
    have hj' := (mem_logarithmic_block_indices
      (show (0 : ℝ) ≤ 7 / 6 by norm_num) (show (7 / 6 : ℝ) ≤ 5 / 4 by norm_num) hδ₀ j).mp hj
    have hα : α ∈ Set.Icc (7 / 6 : ℝ) (5 / 4) := ⟨hj'.1.le, hj'.2⟩
    have hl : 0 < l := by dsimp [l]; linarith only [hα.1, hν]
    have hu : 0 < u := by dsimp [u]; linarith only [hα.2, hνsmall]
    have hP : x ^ α = r ^ j := fsix_geometric_scale hx hr j
    have hsumEq : abs_sixthBranchObservedBlock w x r ν j =
        ∑ p ∈ (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime, weightedRoughSum a ⌊2 * r ^ j⌋₊ p p := rfl
    have hEpos : 0 ≤ E x j := by
      rw [hE hx j]
      exact mul_nonneg hx₀.le
        (add_nonneg (div_nonneg (mul_nonneg hI.le hC) hxL.le) (Real.rpow_nonneg hx₀.le _))
    change (1 - loss) * (Xb * Real.log x) * (fSixShiftedLower ν α * δ x) - E x j ≤
      abs_sixthBranchObservedBlock w x r ν j
    by_cases hlu : l ≤ u
    · have hRec : 0 ≤ 1 / l - 1 / u := sub_nonneg.mpr (one_div_le_one_div_of_le hl hlu)
      have hF : fSixShiftedLower ν α = c * α * (1 / l - 1 / u) := by
        unfold fSixShiftedLower
        rw [← show l = α - 1 + 3 * ν by rfl, ← show u = (2 - α) / 3 - 2 * ν by rfl,
          max_eq_right hRec]
      have h := hLocalx α hα l u le_rfl hlu le_rfl
      dsimp only at h
      change Xb * (((c - ε) * Real.log r) * (α * (1 / l - 1 / u)) - C / Real.log x) -
        x ^ (1 - d / 2) ≤ _ at h
      rw [hP] at h
      rw [hsumEq, hF]
      refine le_trans (le_of_eq ?_) h
      rw [show E x j = Xb * C / Real.log x + x ^ (1 - d / 2) by rfl]
      rw [show (1 - loss) * (Xb * Real.log x) * (c * α * (1 / l - 1 / u) * δ x) =
        (1 - loss) * Xb * c * α * (1 / l - 1 / u) * (δ x * Real.log x) by ring, hδL]
      unfold ε
      ring
    · have hRec : 1 / l - 1 / u ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le hu (le_of_not_ge hlu))
      have hF : fSixShiftedLower ν α = 0 := by
        unfold fSixShiftedLower
        rw [← show l = α - 1 + 3 * ν by rfl, ← show u = (2 - α) / 3 - 2 * ν by rfl,
          max_eq_left hRec, mul_zero]
      rw [hF, zero_mul, mul_zero, zero_sub, hsumEq]
      exact (neg_nonpos.mpr hEpos).trans (Finset.sum_nonneg fun p _ =>
        weightedRoughSum_nonneg a (abs_fsix_observed_weight_nonneg w hw hx₀ hr (r ^ j)) _ p p)
  have hM : 0 ≤ Xb * Real.log x := mul_nonneg hXb hxL.le
  have hFac : 0 ≤ (1 - loss) * (Xb * Real.log x) :=
    mul_nonneg (by norm_num [loss]) hM
  have hSavings := mul_le_mul_of_nonneg_left hsum.le hFac
  have hBound := le_trans (le_abs_self (∑ j ∈ J x, E x j)) hSmallx
  have hTotal := Finset.sum_le_sum hpre
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hTotal
  have hNumeric : (5979 : ℝ) / 100000 + 1 / 10 ^ 7 ≤ (1 - loss) * (597902 / 10000000) := by
    norm_num [loss]
  have hComp := mul_le_mul_of_nonneg_right hNumeric hM
  have hηEq : η * (x * Real.log x) = (1 / 10 ^ 7 : ℝ) * (Xb * Real.log x) := by
    unfold η Xb
    ring
  rw [hηEq] at hBound
  change (5979 : ℝ) / 100000 * (Xb * Real.log x) ≤
    ∑ j ∈ J x, abs_sixthBranchObservedBlock w x r ν j
  have hScaled : ((5979 : ℝ) / 100000 + 1 / 10 ^ 7) * (Xb * Real.log x) ≤
      (1 - loss) * (Xb * Real.log x) * (597902 / 10000000) :=
    hComp.trans_eq (by ring)
  rw [add_mul] at hScaled
  have hCompare := hScaled.trans hSavings
  have hWithError :
      (5979 : ℝ) / 100000 * (Xb * Real.log x) + (∑ j ∈ J x, E x j) ≤
        (1 - loss) * (Xb * Real.log x) *
          (∑ j ∈ J x, fSixShiftedLower ν ((j : ℝ) * δ x) * δ x) :=
    (add_le_add (le_refl _) hBound).trans hCompare
  exact (le_sub_iff_add_le.mpr hWithError).trans hTotal


theorem abs_middle_prime_window_with_sixth_branch (w : AbsCountFamily) (hw : True)
    {x r ν : ℝ} (hx : 1 < x) (hr : 1 < r) (hν : 0 ≤ ν) (hBig : 2 ≤ x ^ (1 / 6 : ℝ))
    (j : ℕ) (hP : x ≤ r ^ j) :
    let δ := Real.log r / Real.log x
    let J := logarithmicBlockIndices (7 / 6) (5 / 4) δ
    let P := r ^ j
    let Z := ⌊x ^ (1 / 6 : ℝ)⌋₊
    let W := abs_observedTailPrimeWeight w x r P
    (∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime, W p) ≤
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z - (if j ∈ J then abs_sixthBranchObservedBlock w x r ν j else 0) := by
  intro δ J P Z W
  have hx₀ := zero_lt_one.trans hx
  have hP₀ : 0 < P := hx₀.trans_le hP
  have hZ : Z ≤ ⌊P⌋₊ := Nat.floor_mono ((by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1 / 6 : ℝ) ≤ 1) :
      x ^ (1 / 6 : ℝ) ≤ x).trans hP)
  have hW : ∀ n, 0 ≤ W n := abs_fsix_observed_weight_nonneg w hw hx₀ hr P
  let S := (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ ⌊2 * P⌋₊ ∧ ⌊P⌋₊ ≤ p := by
    obtain ⟨hp, hpP⟩ := Finset.mem_filter.mp hp
    exact ⟨hpP, (Finset.mem_Ioc.mp hp).2, (Finset.mem_Ioc.mp hp).1.le⟩
  by_cases hj : j ∈ J
  · rw [if_pos hj]
    let α := (j : ℝ) * δ
    let l := α - 1 + 3 * ν
    let u := (2 - α) / 3 - 2 * ν
    let R := (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime
    have hδ : 0 < δ := div_pos (Real.log_pos hr) (Real.log_pos hx)
    have hα := (mem_logarithmic_block_indices (show (0 : ℝ) ≤ 7 / 6 by norm_num)
      (show (7 / 6 : ℝ) ≤ 5 / 4 by norm_num) hδ j).mp hj
    have hL : (1 / 6 : ℝ) ≤ l := by unfold l α; linarith only [hα.1, hν]
    have hU : u ≤ 1 := by unfold u α; linarith only [hα.1, hν]
    have hScale : x ^ α = P := fsix_geometric_scale hx hr j
    have hP' : 2 * x ≤ P := by
      rw [← hScale]
      calc
        _ ≤ x * x ^ (1 / 6 : ℝ) := by simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left hBig hx₀.le
        _ = x ^ ((1 : ℝ) + 1 / 6) := by rw [Real.rpow_add hx₀, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hα.1])
    have hR : R ⊆ (Finset.Ico Z ⌊P⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp, hpPrime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpL, hpU⟩ := Finset.mem_Ioc.mp hp
      have hpZ : Z ≤ p := (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le hL)).trans hpL.le
      have hpX : (p : ℝ) ≤ x := ((Nat.le_floor_iff (Real.rpow_nonneg hx₀.le _)).mp hpU).trans
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hU)
      have hpF : p + 1 ≤ ⌊P⌋₊ := Nat.le_floor (by push_cast; linarith only [hpX, hx, hP'])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpZ, Nat.lt_of_succ_le hpF⟩, hpPrime⟩
    exact finite_prime_window_subtract_rough W hW ⌊2 * P⌋₊ hZ S R hS hR
  · rw [if_neg hj]
    simpa only [Finset.sum_empty] using finite_prime_window_subtract_rough W hW ⌊2 * P⌋₊ hZ S ∅ hS
      (Finset.empty_subset _)


set_option maxHeartbeats 1700000 in
theorem abs_middle_prime_window_from_lower_typeii_edge (w : AbsCountFamily) (hw : True)
    {x r ν : ℝ} (hx : 1 < x) (hr : 1 < r) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
    (hBig : 2 ≤ x ^ (1 / 6 : ℝ)) (j : ℕ)
    (hj : j ∈ logarithmicBlockIndices (7 / 6) (5 / 4) (Real.log r / Real.log x)) :
    let δ := Real.log r / Real.log x
    let α := (j : ℝ) * δ
    let P := r ^ j
    let z := ⌊x ^ (α - 1 + 3 * ν)⌋₊ + 1
    let W := abs_observedTailPrimeWeight w x r P
    (∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime, W p) ≤
      weightedRoughSum W ⌊2 * P⌋₊ 1 z - abs_sixthBranchObservedBlock w x r ν j := by
  intro δ α P z W
  have hx₀ := zero_lt_one.trans hx
  have hδ : 0 < δ := div_pos (Real.log_pos hr) (Real.log_pos hx)
  have hα := (mem_logarithmic_block_indices (by norm_num : (0 : ℝ) ≤ 7 / 6)
    (by norm_num : (7 / 6 : ℝ) ≤ 5 / 4) hδ j).mp hj
  have hP : x ^ α = P := fsix_geometric_scale hx hr j
  have hP₂ : 2 * x ≤ P := by
    rw [← hP]
    calc
      _ ≤ x * x ^ (1 / 6 : ℝ) := by
        simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left hBig hx₀.le
      _ = x ^ ((1 : ℝ) + 1 / 6) := by rw [Real.rpow_add hx₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hα.1])
  let l := α - 1 + 3 * ν
  let u := (2 - α) / 3 - 2 * ν
  let S := (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime
  let R := (Finset.Ioc ⌊x ^ l⌋₊ ⌊x ^ u⌋₊).filter Nat.Prime
  have h₁ : l ≤ 1 := by dsimp only [l]; linarith only [hα.2,hν']
  have h₂ : u ≤ 1 := by dsimp only [u]; linarith only [hα.1,hν]
  have hBound {a : ℝ} (ha : a ≤ 1) : (⌊x ^ a⌋₊ : ℝ) ≤ x :=
    (Nat.floor_le (Real.rpow_nonneg hx₀.le _)).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le ha)
  have hZ : z ≤ ⌊P⌋₊ := Nat.le_floor (by
    change ((⌊x ^ l⌋₊ + 1 : ℕ) : ℝ) ≤ P
    push_cast
    linarith only [hBound h₁,hP₂,hx])
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ ⌊2 * P⌋₊ ∧ ⌊P⌋₊ ≤ p := by
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    exact ⟨hp', (Finset.mem_Ioc.mp hp).2, (Finset.mem_Ioc.mp hp).1.le⟩
  have hR : R ⊆ (Finset.Ico z ⌊P⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpL,hpU⟩ := Finset.mem_Ioc.mp hp
    have hpX : (p : ℝ) ≤ x := (show (p : ℝ) ≤ (⌊x ^ u⌋₊ : ℝ) by exact_mod_cast hpU).trans (hBound h₂)
    have hpP : p + 1 ≤ ⌊P⌋₊ := Nat.le_floor (by push_cast; linarith only [hpX,hP₂,hx])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.succ_le_iff.mpr hpL, Nat.lt_of_succ_le hpP⟩,hp'⟩
  exact finite_prime_window_subtract_rough W (abs_fsix_observed_weight_nonneg w hw hx₀ hr P)
    ⌊2 * P⌋₊ hZ S R hS hR


theorem abs_middle_grid_observed_block_reduction (w : AbsCountFamily) (hw : True)
    {x : ℕ} (hx : 1 < x) {r ν e Xb U E : ℝ} (hr : 1 < r) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
    (hE : 0 ≤ E) (he : 0 ≤ e) (hXb : 0 < Xb) (hXb' : Xb = w.mass * (x : ℝ))
    (hBig : 2 ≤ (x : ℝ) ^ (1 / 6 : ℝ)) (hZ : 2 ≤ ⌊(x : ℝ) ^ (1 / 6 : ℝ)⌋₊) (j : ℕ)
    (hU : U = ∫ t in (1 : ℝ)..r ^ 2, (smoothModulusWeight r t / t) * Real.log (r ^ j * t))
    (hGrid : ∀ i < 256, ∀ α ∈ Icc (recursiveGridLeft i) (recursiveGridRight i),
      0 < recursiveGridCellSaving i →
      let P := (x : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w x r P k / Xb
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤
        (4 * α - gridUnit switchingGridScale (recursiveGridCellSaving i)) * Real.log r + e) :
    let δ := Real.log r / Real.log (x : ℝ)
    let E₆ := if j ∈ logarithmicBlockIndices (7 / 6) (5 / 4) δ then abs_sixthBranchObservedBlock w x r ν j else 0
    let P := r ^ j
    let V := Xb * U * (2 / (3 - 6 * ν) + ν) / Real.log (⌊(x : ℝ) ^ (1 / 6 : ℝ)⌋₊ : ℕ)
    let A := ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime, abs_observedTailPrimeWeight w x r P p
    A ≤ V + E - E₆ →
      A ≤ V + (E + Xb * e) - E₆ - Xb * Real.log r * recursiveGridWindowWeight δ j := by
  intro δ E₆ P V A hBasic
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hδ : 0 < δ := div_pos (Real.log_pos hr) (Real.log_pos hxR)
  by_cases h : ∃ i < 256, j ∈ logarithmicBlockIndices (recursiveGridLeft i) (recursiveGridRight i) δ
  · obtain ⟨i,hi,hi'⟩ := h
    rw [recursive_grid_window_weight_value hδ hi hi']
    by_cases hSave : 0 < recursiveGridCellSaving i
    · let α := (j : ℝ) * δ
      obtain ⟨hL,hLR,hR⟩ := recursive_grid_window_endpoints hi
      have hCell := (mem_logarithmic_block_indices ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans hL) hLR hδ j).mp hi'
      have hα : α ∈ Icc (recursiveGridLeft i) (recursiveGridRight i) := ⟨hCell.1.le,hCell.2⟩
      have hα₀ : 0 ≤ α := (by norm_num : (0 : ℝ) ≤ 7 / 6).trans (hL.trans hα.1)
      have hP : (x : ℝ) ^ α = P := fsix_geometric_scale hxR hr j
      have hType := hGrid i hi α hα hSave
      have hR' := recursive_grid_window_subset hδ hi hi'
      have hPrime := abs_middle_prime_window_from_lower_typeii_edge w hw hxR hr hν hν' hBig j hR'
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      let W := abs_observedTailPrimeWeight w (x : ℝ) r P
      have hNorm : weightedRoughSum (fun k => W k / Xb) ⌊2 * P⌋₊ 1 Z =
          weightedRoughSum W ⌊2 * P⌋₊ 1 Z / Xb := by simp only [weightedRoughSum,Finset.sum_div]
      dsimp only at hType
      rw [hP,hNorm,div_le_iff₀ hXb] at hType
      have hLJ : α * Real.log (x : ℝ) * Real.log r ≤ U := by
        rw [hU,← Real.log_rpow (zero_lt_one.trans hxR),hP]
        exact middle_smooth_log_mass_lower hr (pow_pos (zero_lt_one.trans hr) j)
      have hV := mul_le_mul_of_nonneg_left (middle_sieve_baseline_ge_four hr hxR hν hν' hα₀ hZ hLJ) hXb.le
      have hV' : Xb * (4 * α * Real.log r) ≤ V := by
        simpa only [V,mul_div_assoc,mul_assoc] using hV
      change A ≤ weightedRoughSum W ⌊2 * P⌋₊ 1 Z - abs_sixthBranchObservedBlock w x r ν j at hPrime
      rw [show E₆ = abs_sixthBranchObservedBlock w x r ν j from if_pos hR']
      nlinarith only [hPrime,hV',hType,hE]
    · have hz : recursiveGridCellSaving i = 0 := Nat.eq_zero_of_not_pos hSave
      simp only [hz,gridUnit,Nat.cast_zero,zero_div,mul_zero,sub_zero]
      linarith only [hBasic,mul_nonneg hXb.le he]
  · have hz : recursiveGridWindowWeight δ j = 0 := by
      unfold recursiveGridWindowWeight
      exact Finset.sum_eq_zero (fun i hi => if_neg (fun hi' => h ⟨i,Finset.mem_range.mp hi,hi'⟩))
    rw [hz,mul_zero,sub_zero]
    linarith only [hBasic,mul_nonneg hXb.le he]


theorem abs_prime_band_mass_le_smooth_windows (w : AbsCountFamily)
    (_hw : True) {x : ℕ} (hx : 1 < x) (_hSupport : True)
    {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) {z : ℕ} (hz : z ≤ x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hMesh : Real.log r / Real.log (x : ℝ) ≤ a) :
    let δ := Real.log r / Real.log (x : ℝ)
    absPrimeSum w x (fun p => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b) ≤
      ∑ j ∈ tailModulusCoverIndices a b δ,
        ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ z ≤ p),
          abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
  intro δ
  classical
  let keep := fun (p : ℕ) => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b
  let P := LpfBaselineRootPhases.primeModuli x keep
  let J := tailModulusCoverIndices a b δ
  let W (p : ℕ) := w.val (x : ℝ) p * Real.log (p : ℝ)
  have hP_iff (p : ℕ) : p ∈ P ↔ p ∈ Finset.Ioc x ((2 * x) ^ 2 + 1) ∧ p.Prime ∧ keep p := by
    unfold P LpfBaselineRootPhases.primeModuli
    simp only [Finset.mem_filter]
  have hx₀ : 0 < x := Nat.zero_lt_one.trans hx
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hPart (p : ℕ) (hp : p ∈ P) :
      W p = ∑ j ∈ J, abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
    have hpA : keep p := ((hP_iff p).mp hp).2.2
    have hCover := tail_modulus_windows_cover hxR hr ha hab hMesh hpA.1.le hpA.2
    change (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) = 1 at hCover
    calc
      _ = (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) * W p := by
        rw [hCover, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold W abs_observedTailPrimeWeight; ring
  change (∑ p ∈ P, W p) ≤ _
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hPart
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      let Q := Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊
      let f := abs_observedTailPrimeWeight w (x : ℝ) r (r ^ j)
      have hPpos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
      have hPnonneg (p : ℕ) : 0 ≤ f p :=
        abs_observed_tail_prime_weight_nonneg w trivial hx₀ trivial hr (r ^ j) p
      have hSum : (∑ p ∈ P, f p) = ∑ p ∈ P.filter (fun p => p ∈ Q), f p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro p hp hn
        exact abs_observed_tail_prime_weight_zero_outside w (x : ℝ) hPpos hr hr₂
          (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
      rw [hSum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hPnonneg p)
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpPrime, _⟩ := (hP_iff p).mp hpP
      exact Finset.mem_filter.mpr ⟨hpQ, hpPrime, hz.trans ((Finset.mem_Ioc.mp hpI).1.le)⟩

theorem abs_middle_prime_band_of_uniform_typeI_typeII_and_grid (w : AbsCountFamily)
    (hw : True)
    (hSupport : True)
    (hI : 0 < w.mass) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (10 : ℝ) ^ 20) (hd : 0 < d) (hη : 0 < η)
    (e : ℝ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hTypeI : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (5 / 4 : ℝ) →
      abs_smoothRootTypeIDiscrepancy w (x : ℝ) r P (w.mass * x)
        ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊ ≤ (x : ℝ) * e x)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      abs_SixthBranchTypeII w x (w.mass * x) ν (x ^ (1 - d)))
    (hGrid : ∀ᶠ x : ℕ in atTop, ∀ i ∈ Finset.range 256, ∀ α ∈ Icc (recursiveGridLeft i) (recursiveGridRight i),
      0 < recursiveGridCellSaving i →
      let P := (x : ℝ) ^ α
      let W (k : ℕ) := abs_observedTailPrimeWeight w x r P k / (w.mass * (x : ℝ))
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤
        (4 * α - gridUnit switchingGridScale (recursiveGridCellSaving i)) * Real.log r +
          η / (2 * (((5 / 4 : ℝ) - 7 / 6 + 3) / Real.log r))) :
    ∀ᶠ x : ℕ in atTop,
      absPrimeSum w x
        (fun p => (x : ℝ) ^ (7 / 6 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (5 / 4 : ℝ)) ≤
      (29 / 72 - 5979 / 100000 + 3 * ν + η - endpointRecursiveBlockSaving r x) * (w.mass * (x : ℝ) * Real.log (x : ℝ)) := by
  let a : ℝ := 7 / 6
  let b : ℝ := 5 / 4
  let s : ℝ := 3 - 6 * ν
  let I := w.mass
  let z (x : ℝ) := ⌊x ^ (1 / 6 : ℝ)⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let K := (b - a + 3) / Real.log r
  let eG := η / (2 * K)
  have hb : 0 ≤ b := by norm_num [b]
  have ha : 0 ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hK : 0 < K := div_pos (by linarith only [hab]) (Real.log_pos hr)
  have hνsmall : ν ≤ 1 / 100 := hν'.trans (by norm_num)
  have hs : 3 / 2 ≤ s := by unfold s; linarith only [hνsmall]
  have hs' : s ≤ 3 := by unfold s; linarith only [hν]
  have hzT : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))
  have hδ : Tendsto δ atTop (nhds 0) := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  obtain ⟨C, hC, hWin⟩ := abs_middle_observed_rough_window_sieve_bound hr hr₂ hν
    (show (0 : ℝ) < 1 / 32 by norm_num) hs hs'
  let err (x : ℝ) := |e x| + (C * I) * ((1 + b * Real.log x) * x ^ (-7 / 64 : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    simpa only [abs_zero, mul_zero, add_zero] using
      he.abs.add ((tendsto_tail_model_error_factor b).const_mul (C * I))
  have hErrSmall := herr.eventually_lt_const (div_pos (mul_pos (show 0 < η / 2 by positivity) hI) hK)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSix := abs_sixth_branch_geometric_sum_of_source_typeII w trivial hI hr hr₂ hν hν' hd hTypeII
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hc.eventually (hδ.eventually_lt_const (show (0 : ℝ) < 1 / 12 by norm_num)),
    hc.eventually (hzT.eventually_ge_atTop 2), hc.eventually (hzT.eventually hWin), hTypeI,
    hc.eventually hErrSmall, hc.eventually (middle_rough_coefficient_eventually_upper hr hν hνsmall),
    hc.eventually hSix, hGrid, hc.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).eventually_ge_atTop 2)]
    with x hx hδSmall hz₀ hW hT hE hCoefficient hF hGrid hBig
  let X : ℝ := x
  let Xb := I * X
  let Z := z X
  let D := ⌊(Z : ℝ) ^ s⌋₊
  let J := tailModulusCoverIndices a b (δ X)
  let R := logarithmicBlockIndices a b (δ X)
  let F (j : ℕ) := abs_sixthBranchObservedBlock w X r ν j
  let U (j : ℕ) := ∫ t in (1 : ℝ)..r ^ 2,
    (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (r ^ j * t)
  have hxR : (1 : ℝ) < X := by
    dsimp only [X]
    exact_mod_cast hx
  have hx₀ := zero_lt_one.trans hxR
  have hLog := Real.log_pos hxR
  have hTwoZ : 2 ≤ Z := hz₀
  have hLogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hD : (D : ℝ) ≤ X ^ (1 / 2 - ν) := middle_rough_fixed_level_le hxR.le hνsmall
  have hDL : D ≤ ⌊X ^ (1 / 2 - ν)⌋₊ := Nat.le_floor hD
  have hDhalf : (D : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hxR.le (by linarith only [hν]))
  have hδx : 0 < δ X := div_pos (Real.log_pos hr) hLog
  have hδa : δ X ≤ a := hδSmall.le.trans (by norm_num [a])
  have hCard0 : (J.card : ℝ) * δ X ≤ b - a + 3 :=
    tail_modulus_cover_card_le ha hab hδx hδa (hδSmall.le.trans (by norm_num))
  have hCard : (J.card : ℝ) ≤ K * Real.log X := by
    rw [show K * Real.log X = (b - a + 3) / δ X by
      unfold δ K
      field_simp [hLog.ne', (Real.log_pos hr).ne'] <;> ring]
    exact (le_div_iff₀ hδx).mpr hCard0
  have hWindow (j : ℕ) (hj : j ∈ J) :
      (∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime, abs_observedTailPrimeWeight w X r (r ^ j) p) ≤
      Xb * U j * (2 / s + ν) / Real.log (Z : ℝ) + X * err X - (if j ∈ R then F j else 0) := by
    let P := r ^ j
    have hP := middle_modulus_window_scale_bounds hxR hr hδSmall.le hj
    have hCut : (D : ℝ) ≤ P := hDhalf.trans ((by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hxR.le (by norm_num : (1 / 2 : ℝ) ≤ 1))
      : X ^ (1 / 2 : ℝ) ≤ X).trans hP.1)
    have hTlocal : abs_smoothRootTypeIDiscrepancy w X r P Xb D ≤ X * e X := by
      refine le_trans ?_ (hT P hP.1 hP.2)
      unfold abs_smoothRootTypeIDiscrepancy
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hDL⟩)
        (fun _ _ _ => abs_nonneg _)
    have h₁ := hW w trivial hx₀ P Xb (X * e X)
      (hxR.le.trans hP.1) hCut hXb hTlocal
    have hLogP : Real.log P ≤ b * Real.log X := by
      have h := Real.log_le_log (hx₀.trans_le hP.1) hP.2
      rwa [Real.log_rpow hx₀] at h
    have hPow := tail_model_error_power_bound hxR.le hP.1 hDhalf
    have hModel : C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
        X * ((C * I) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ))) := by
      have hLogMajor : 1 + Real.log P ≤ 1 + b * Real.log X := by linarith only [hLogP]
      have hQ := mul_le_mul hLogMajor hPow
        (mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hP.1).le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (by linarith only [mul_nonneg hb hLog.le] : 0 ≤ 1 + b * Real.log X)
      calc
        _ = (C * Xb) * ((1 + Real.log P) * (P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hQ (mul_nonneg hC.le hXb)).trans_eq (by unfold Xb; ring)
    refine (abs_middle_prime_window_with_sixth_branch w trivial hxR hr hν.le hBig j hP.1).trans
      (sub_le_sub_right (h₁.trans ?_) _)
    change Xb * U j * (2 / s + ν) / Real.log ↑Z + X * e X + _ ≤
      Xb * U j * (2 / s + ν) / Real.log ↑Z + X * err X
    have hE₁ := mul_le_mul_of_nonneg_left (le_abs_self (e X)) hx₀.le
    unfold err
    rw [mul_add]
    linarith only [hModel, hE₁]
  have hMain : (∑ j ∈ J, Xb * U j * (2 / s + ν) / Real.log (Z : ℝ)) ≤
      (29 / 72 + 3 * ν) * (Xb * Real.log X) := by
    have hIdentity : (∑ j ∈ J, Xb * U j * (2 / s + ν) / Real.log (Z : ℝ)) =
        (((2 / s + ν) / (Real.log (Z : ℝ) / Real.log X)) * (∑ j ∈ J, U j / Real.log X ^ 2)) *
          (Xb * Real.log X) := by
      simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp [hLog.ne', hLogZ.ne'] <;> ring_nf <;>
        rw [mul_assoc, mul_inv_cancel₀ hLog.ne', mul_one]
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hCoefficient (mul_nonneg hXb hLog.le)
  have hErr₀ : 0 ≤ err X := add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC.le hI.le)
      (mul_nonneg (by linarith only [mul_nonneg hb hLog.le]) (Real.rpow_nonneg hx₀.le _)))
  have hErrSum : (J.card : ℝ) * (X * err X) ≤ (η / 2) * (Xb * Real.log X) := by
    calc
      _ ≤ (K * Real.log X) * (X * err X) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hx₀.le hErr₀)
      _ ≤ (K * Real.log X) * (X * ((η / 2) * I / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE.le hx₀.le) (mul_nonneg hK.le hLog.le)
      _ = _ := by unfold Xb; field_simp [hK.ne'] <;> ring
  have hSub : (∑ j ∈ J, if j ∈ R then F j else 0) = ∑ j ∈ R, F j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨logarithmic_block_subset_cover a b (δ X) h, h⟩⟩
  have heG : 0 ≤ eG := by unfold eG; positivity
  have hAdj : (J.card : ℝ) * (Xb * eG) ≤ (η / 2) * (Xb * Real.log X) := by
    refine (mul_le_mul_of_nonneg_right hCard (mul_nonneg hXb heG)).trans_eq ?_
    unfold eG
    field_simp [hK.ne'] <;> ring
  have hAllErr : (∑ j ∈ J, (X * err X + Xb * eG)) ≤ η * (Xb * Real.log X) := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith only [hErrSum,hAdj]
  let Prime (j : ℕ) := ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
    abs_observedTailPrimeWeight w X r (r ^ j) p
  let Base (j : ℕ) := Xb * U j * (2 / s + ν) / Real.log (Z : ℝ)
  let H (j : ℕ) := if j ∈ R then F j else 0
  have hWindow' (j : ℕ) (hj : j ∈ J) :
      Prime j ≤ Base j + (X * err X + Xb * eG) - H j - Xb * Real.log r * recursiveGridWindowWeight (δ X) j := by
    exact abs_middle_grid_observed_block_reduction w trivial hx hr hν.le hνsmall
      (mul_nonneg hx₀.le hErr₀) heG (mul_pos hI hx₀) rfl hBig hTwoZ j rfl
      (fun i hi => hGrid i (Finset.mem_range.mpr hi)) (hWindow j hj)
  have hSix : (5979 : ℝ) / 100000 * (Xb * Real.log X) ≤ ∑ j ∈ J, H j := by
    change _ ≤ ∑ j ∈ J, (if j ∈ R then F j else 0)
    rw [hSub]
    exact hF
  have hSum := middle_geometric_sum_with_grid_reduction hr hx (logarithmic_block_subset_cover a b (δ X))
    Prime Base (fun _ => X * err X + Xb * eG) H hWindow' hMain hAllErr hSix
  have hCover := abs_prime_band_mass_le_smooth_windows w hw hx hSupport hr hr₂ (Nat.zero_le x) ha hab hδa
  simp only [zero_le,and_true] at hCover
  exact hCover.trans (hSum.trans_eq (by push_cast; ring))



theorem abs_tail_window_typei_of_smooth_typei (w : AbsCountFamily) {x r P Xb ν : ℝ} (hx : 0 < x) :
    abs_tailWindowTypeIDiscrepancy w x r P Xb ⌊x ^ ((1 / 2 - ν) / 2)⌋₊ ≤
      abs_smoothRootTypeIDiscrepancy w x r P Xb ⌊x ^ (1 / 2 - ν)⌋₊ := by
  let z := ⌊x ^ ((1 / 2 - ν) / 2)⌋₊
  have hz : z ^ 2 ≤ ⌊x ^ (1 / 2 - ν)⌋₊ := by
    have h₀ : (z : ℝ) ≤ x ^ ((1 / 2 - ν) / 2) := Nat.floor_le (Real.rpow_nonneg hx.le _)
    have h := pow_le_pow_left₀ (Nat.cast_nonneg z) h₀ 2
    rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact Nat.le_floor (by simpa only [Nat.cast_pow] using h)
  unfold abs_tailWindowTypeIDiscrepancy abs_smoothRootTypeIDiscrepancy fsixWindowWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hz⟩)
    (fun _ _ _ => abs_nonneg _)

set_option maxHeartbeats 800000 in
theorem abs_short_strip_err_eventually {mass r ν d η C : ℝ}
    (hI : 0 < mass) (hr : 1 < r) (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hd : 0 < d) (hη : 0 < η)
    (hlog5_small : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 5 ≤ x ^ (1 / 8 : ℝ)) :
    let β : ℝ := (1 / 2 - ν) / 2
    ∀ᶠ x : ℝ in atTop,
      ((Real.log (16 * (Real.log x) ^ 4) / Real.log r + 3) *
        (mass * ((Real.log (8 * x) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log x) +
          x ^ (-d) +
          C * mass * (1 + Real.log (8 * x)) * (x / (Real.log x) ^ 5) ^ (-1 / 4 : ℝ) *
            (x ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ))) ≤
      η * (mass * Real.log x) := by
  intro β
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hdiv_zero : Tendsto (fun x : ℝ => Real.log (16 * (Real.log x) ^ 4) / Real.log x) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log (16 * u ^ 4) / u) atTop (nhds 0) := by
      have hA : Tendsto (fun u : ℝ => Real.log 16 / u) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hB : Tendsto (fun u : ℝ => 4 * (Real.log u / u)) atTop (nhds 0) := by
        simpa using ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.const_mul 4)
      have hAB := hA.add hB
      rw [add_zero] at hAB
      refine hAB.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun u hu => ?_)
      dsimp only
      rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_pos hu 4).ne', Real.log_pow]
      simp only [Nat.cast_ofNat]
      ring
    exact h1.comp Real.tendsto_log_atTop
  have hpow_neg : Tendsto (fun x : ℝ => x ^ (-d)) atTop (nhds 0) := tendsto_rpow_neg_atTop hd
  have hmod_zero : Tendsto (fun x : ℝ =>
      (1 + Real.log (8 * x)) * (x / (Real.log x) ^ 5) ^ (-1 / 4 : ℝ) *
        (x ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ)) atTop (nhds 0) := by
    have hdom : Tendsto (fun x : ℝ => (1 + Real.log (8 * x)) * x ^ (-(1 / 16 : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 16 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)
      have h2 : Tendsto (fun x : ℝ => Real.log 8 * x ^ (-(1 / 16 : ℝ))) atTop (nhds 0) := by
        simpa using h1.const_mul (Real.log 8)
      have h3 : Tendsto (fun x : ℝ => Real.log x * x ^ (-(1 / 16 : ℝ))) atTop (nhds 0) := by
        have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).tendsto_div_nhds_zero
        refine this.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => ?_)
        dsimp only
        rw [Real.rpow_neg hx.le, div_eq_mul_inv]
      have h123 := (h1.add h2).add h3
      rw [add_zero, add_zero] at h123
      refine h123.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => ?_)
      dsimp only
      rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hx.ne']; ring
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop (10 : ℝ)] with x hx
      have hlp : 0 < Real.log x := Real.log_pos (by linarith)
      have hl8 : 0 ≤ Real.log (8 * x) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [eventually_ge_atTop (10 : ℝ), hlog5_small] with x hx h5
      have hx0 : 0 < x := by linarith
      have hx1 : 1 ≤ x := by linarith
      have hlp : 0 < Real.log x := Real.log_pos (by linarith)
      have hl8 : 0 ≤ Real.log (8 * x) := Real.log_nonneg (by linarith)
      have hbase : x ^ (7 / 8 : ℝ) ≤ x / (Real.log x) ^ 5 := by
        rw [le_div_iff₀ (pow_pos hlp 5)]
        calc x ^ (7 / 8 : ℝ) * (Real.log x) ^ 5
            ≤ x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by gcongr
          _ = x := by rw [← Real.rpow_add hx0]; norm_num
      have hneg : (x / (Real.log x) ^ 5) ^ (-1 / 4 : ℝ) ≤ (x ^ (7 / 8 : ℝ)) ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 _) hbase (by norm_num)
      calc _ ≤ (1 + Real.log (8 * x)) * (x ^ (7 / 8 : ℝ)) ^ (-1 / 4 : ℝ) * (x ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ) := by
            gcongr
        _ = (1 + Real.log (8 * x)) * x ^ (-5 / 64 : ℝ) := by
            rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, mul_assoc, ← Real.rpow_add hx0]
            congr 2; norm_num
        _ ≤ (1 + Real.log (8 * x)) * x ^ (-(1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
  have hlog8_ratio : Tendsto (fun x : ℝ => (Real.log (8 * x) + 2 * Real.log r) / Real.log x) atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log 8 + 2 * Real.log r) / Real.log x) atTop (nhds 0) :=
      Real.tendsto_log_atTop.const_div_atTop _
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).add h1
    rw [add_zero] at h2
    refine h2.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx => ?_)
    have hlp : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    dsimp only
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (zero_lt_one.trans hx).ne']
    field_simp [hlp]
    ring
  have hmain_lim : Tendsto (fun x : ℝ =>
      (Real.log (16 * (Real.log x) ^ 4) / Real.log r + 3) / Real.log x *
      (mass * ((Real.log (8 * x) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log x) +
        x ^ (-d) +
        C * mass * (1 + Real.log (8 * x)) * (x / (Real.log x) ^ 5) ^ (-1 / 4 : ℝ) *
          (x ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ))) atTop (nhds 0) := by
    have hA : Tendsto (fun x : ℝ => (Real.log (16 * (Real.log x) ^ 4) / Real.log r + 3) / Real.log x) atTop (nhds 0) := by
      have h1 := (hdiv_zero.div_const (Real.log r)).add (Real.tendsto_log_atTop.const_div_atTop (3 : ℝ))
      rw [zero_div, add_zero] at h1
      refine h1.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx => ?_)
      ring
    have hB : Tendsto (fun x : ℝ =>
        mass * ((Real.log (8 * x) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log x) +
          x ^ (-d) +
          C * mass * (1 + Real.log (8 * x)) * (x / (Real.log x) ^ 5) ^ (-1 / 4 : ℝ) *
            (x ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ))
        atTop (nhds (mass * Real.log r * (1 + ν) / (β / 2) + 0 + 0)) := by
      have hB1 : Tendsto (fun x : ℝ =>
          mass * ((Real.log (8 * x) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log x))
          atTop (nhds (mass * Real.log r * (1 + ν) / (β / 2))) := by
        have := hlog8_ratio.const_mul (mass * Real.log r * (1 + ν) / (β / 2))
        rw [mul_one] at this
        refine this.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx => ?_)
        have hlp : Real.log x ≠ 0 := (Real.log_pos hx).ne'
        dsimp only
        field_simp [hlp, hβ.ne']
      have hB3 := hmod_zero.const_mul (C * mass)
      rw [mul_zero] at hB3
      refine (hB1.add hpow_neg).add (hB3.congr' (Eventually.of_forall fun x => by ring))
    simpa using hA.mul hB
  filter_upwards [eventually_gt_atTop (1 : ℝ), hmain_lim.eventually_lt_const (mul_pos hη hI)] with x hx hlt
  have hlp : 0 < Real.log x := Real.log_pos hx
  have h1 := mul_lt_mul_of_pos_right hlt hlp
  rw [mul_right_comm, div_mul_cancel₀ _ hlp.ne'] at h1
  exact h1.le.trans_eq (mul_assoc η mass (Real.log x))

set_option maxHeartbeats 1200000 in
theorem abs_short_prime_strip_upper (w : AbsCountFamily)
    (hI : 0 < w.mass) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hd : 0 < d) (hη : 0 < η)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ 8 * x →
      abs_smoothRootTypeIDiscrepancy w x r P (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d)) :
    ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ (Finset.Ioc ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ (8 * x)).filter Nat.Prime,
        w.val (x : ℝ) p * Real.log (p : ℝ)) ≤ η * (w.mass * (x : ℝ) * Real.log (x : ℝ)) := by
  let β : ℝ := (1 / 2 - ν) / 2
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hr₀ : 0 < r := zero_lt_one.trans hr
  obtain ⟨C, hC, hWin⟩ := abs_tail_observed_window_sieve_bound hr hr₂ hν (show (0 : ℝ) < 1 / 32 by norm_num)
  let z (x : ℝ) := ⌊x ^ β⌋₊
  have hzT : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hβ)
  have hlog5_small : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 5 ≤ x ^ (1 / 8 : ℝ) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x ^ 5 / x ^ (1 / 8 : ℝ)) atTop (nhds 0) := by
      have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 8 : ℝ) / 5 by norm_num)
      have h2 := h1.tendsto_div_nhds_zero.pow 5
      rw [zero_pow (by norm_num)] at h2
      refine h2.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => ?_)
      rw [div_pow, ← Real.rpow_mul_natCast hx.le]
      congr 2; push_cast; ring
    filter_upwards [eventually_gt_atTop (0 : ℝ), h0.eventually_lt_const zero_lt_one] with x hx hlt
    exact ((div_lt_one (Real.rpow_pos_of_pos hx _)).mp hlt).le
  have hstrip_err := abs_short_strip_err_eventually (C := C) hI hr hν hν' hd hη hlog5_small
  have hZlog_lo : ∀ᶠ x : ℝ in atTop, (β / 2) * Real.log x ≤ Real.log (z x : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show 0 < β / 2 by positivity)).eventually_ge_atTop (2 : ℝ)] with x hx h2
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hz_ge : x ^ β / 2 ≤ (z x : ℝ) := by
      have h1 : x ^ β < (z x : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2' : 2 ≤ x ^ β := h2.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hβ]))
      linarith
    have hpow_le : x ^ (β / 2) ≤ (z x : ℝ) := by
      calc x ^ (β / 2) = x ^ (β / 2) * 1 := (mul_one _).symm
        _ ≤ x ^ (β / 2) * (x ^ (β / 2) / 2) := by gcongr; linarith
        _ = x ^ β / 2 := by
            rw [← mul_div_assoc, ← Real.rpow_add hx0]; congr 2; ring
        _ ≤ (z x : ℝ) := hz_ge
    have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpow_le
    rwa [Real.log_rpow hx0] at this
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (10 : ℕ),
    hc.eventually (hzT.eventually_ge_atTop 2),
    hc.eventually (hzT.eventually hWin),
    hc.eventually hTypeI,
    hc.eventually hlog5_small,
    hc.eventually hstrip_err,
    hc.eventually hZlog_lo,
    hc.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (4 * r ^ 2))]
    with x hx hz2 hW hTI h5 hErr hZlog hlogbig
  let X : ℝ := x
  have hxR : (10 : ℝ) < X := by dsimp only [X]; exact_mod_cast hx
  have hx1 : (1 : ℝ) < X := by linarith
  have hx0 : 0 < X := by linarith
  have hLogX : 0 < Real.log X := Real.log_pos hx1
  have hXb : 0 ≤ w.mass * X := mul_nonneg hI.le hx0.le
  let Z := z X
  have hZBound := tail_sieve_level_bounds hx1.le hν.le hν'
  have hzSq : ((Z ^ 2 : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := hZBound.2
  have hA_ge1 : (2 * r ^ 2 : ℝ) ≤ X / (Real.log X) ^ 4 := by
    have h1 : (Real.log X) ^ 5 ≤ X ^ (1 / 8 : ℝ) := h5
    have h2 : X ^ (1 / 8 : ℝ) ≤ X / (Real.log X) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hLogX 4)]
      have hlog45 : (Real.log X) ^ 4 ≤ (Real.log X) ^ 5 :=
        pow_le_pow_right₀ (by nlinarith [hr, hlogbig]) (by norm_num)
      calc X ^ (1 / 8 : ℝ) * (Real.log X) ^ 4
          ≤ X ^ (1 / 8 : ℝ) * (Real.log X) ^ 5 := by gcongr
        _ ≤ X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by gcongr
        _ = X ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        _ = X := Real.rpow_one X
    have h3 : 2 * r ^ 2 ≤ Real.log X := by linarith
    have h4 : Real.log X ≤ (Real.log X) ^ 5 := by
      have hge1 : 1 ≤ Real.log X := by nlinarith [hr]
      calc Real.log X = (Real.log X) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log X) ^ 5 := pow_le_pow_right₀ hge1 (by norm_num)
    linarith
  let lo := ⌊Real.log (X / (Real.log X) ^ 4) / Real.log r⌋₊ - 1
  let hi := ⌊Real.log (8 * X) / Real.log r⌋₊
  have hlo_pos : 1 ≤ ⌊Real.log (X / (Real.log X) ^ 4) / Real.log r⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div hlogr]
    exact Real.log_le_log hr₀ (by nlinarith [hr, hA_ge1])
  have hlo_hi : lo ≤ hi := by
    have h1 : Real.log (X / (Real.log X) ^ 4) ≤ Real.log (8 * X) := by
      apply Real.log_le_log (div_pos hx0 (pow_pos hLogX 4))
      have hge1 : (1 : ℝ) ≤ (Real.log X) ^ 4 := one_le_pow₀ (by nlinarith [hr, hlogbig])
      calc X / (Real.log X) ^ 4 ≤ X / 1 := div_le_div_of_nonneg_left hx0.le zero_lt_one hge1
        _ = X := div_one X
        _ ≤ 8 * X := by linarith
    have := Nat.floor_mono (div_le_div_of_nonneg_right h1 hlogr.le)
    omega
  let J := Finset.Icc lo hi
  have hJ_card : (J.card : ℝ) ≤ Real.log (16 * (Real.log X) ^ 4) / Real.log r + 3 := by
    have hcJ : J.card = hi + 1 - lo := Nat.card_Icc lo hi
    have h1 : (hi : ℝ) ≤ Real.log (8 * X) / Real.log r := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlogr.le)
    have h2 : Real.log (X / (Real.log X) ^ 4) / Real.log r - 1 < ((lo + 1 : ℕ) : ℝ) := by
      have hsub : lo + 1 = ⌊Real.log (X / (Real.log X) ^ 4) / Real.log r⌋₊ := by omega
      rw [hsub]
      linarith [Nat.lt_floor_add_one (Real.log (X / (Real.log X) ^ 4) / Real.log r)]
    have hdiff : Real.log (8 * X) - Real.log (X / (Real.log X) ^ 4) ≤ Real.log (16 * (Real.log X) ^ 4) := by
      rw [← Real.log_div (by positivity) (div_pos hx0 (pow_pos hLogX 4)).ne']
      apply Real.log_le_log (by positivity)
      have hEq : (8 * X) / (X / (Real.log X) ^ 4) = 8 * (Real.log X) ^ 4 := by
        field_simp [hx0.ne', (pow_pos hLogX 4).ne']
      rw [hEq]
      nlinarith [pow_pos hLogX 4]
    have hlo_cast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcJ, hlo_cast]
    have hlo_r : Real.log (X / (Real.log X) ^ 4) / Real.log r - 2 < (lo : ℝ) := by
      push_cast at h2; linarith
    have hdiv_le : (Real.log (8 * X) - Real.log (X / (Real.log X) ^ 4)) / Real.log r ≤
        Real.log (16 * (Real.log X) ^ 4) / Real.log r :=
      div_le_div_of_nonneg_right hdiff hlogr.le
    rw [sub_div] at hdiv_le
    linarith
  have hP_lo (j : ℕ) (hj : j ∈ J) : X / (Real.log X) ^ 5 ≤ r ^ j := by
    have hlo_le : lo ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow : r ^ lo ≤ r ^ j := pow_le_pow_right₀ hr.le hlo_le
    have hlo_gt : Real.log (X / (Real.log X) ^ 4) / Real.log r - 2 ≤ (lo : ℝ) := by
      have hsub : lo + 1 = ⌊Real.log (X / (Real.log X) ^ 4) / Real.log r⌋₊ := by omega
      have h2 := Nat.lt_floor_add_one (Real.log (X / (Real.log X) ^ 4) / Real.log r)
      rw [← hsub] at h2; push_cast at h2; linarith
    have hexp : Real.log (X / (Real.log X) ^ 4) - 2 * Real.log r ≤ (lo : ℝ) * Real.log r := by
      have := mul_le_mul_of_nonneg_right hlo_gt hlogr.le
      rwa [sub_mul, div_mul_cancel₀ _ hlogr.ne'] at this
    have hrl : (X / (Real.log X) ^ 4) / r ^ 2 ≤ r ^ lo := by
      have h1 := Real.exp_le_exp.mpr hexp
      rw [Real.exp_sub, Real.exp_log (div_pos hx0 (pow_pos hLogX 4)),
          show Real.exp (2 * Real.log r) = r ^ 2 by
            rw [show (2 : ℝ) * Real.log r = ((2 : ℕ) : ℝ) * Real.log r by norm_num,
                ← Real.log_pow, Real.exp_log (pow_pos hr₀ 2)],
          show Real.exp ((lo : ℝ) * Real.log r) = r ^ lo by rw [← Real.log_pow, Real.exp_log (pow_pos hr₀ lo)]] at h1
      exact h1
    have hlog_ge : r ^ 2 ≤ Real.log X := by linarith
    calc X / (Real.log X) ^ 5
        = (X / (Real.log X) ^ 4) / Real.log X := by rw [div_div, pow_succ]
      _ ≤ (X / (Real.log X) ^ 4) / r ^ 2 := div_le_div_of_nonneg_left (by positivity) (pow_pos hr₀ 2) hlog_ge
      _ ≤ r ^ lo := hrl
      _ ≤ r ^ j := hpow
  have hP_hi (j : ℕ) (hj : j ∈ J) : r ^ j ≤ 8 * X := by
    have hj_le : j ≤ hi := (Finset.mem_Icc.mp hj).2
    have hhi_le : (hi : ℝ) * Real.log r ≤ Real.log (8 * X) := by
      have := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlogr.le) : (hi : ℝ) ≤ Real.log (8 * X) / Real.log r)
        hlogr.le
      rwa [div_mul_cancel₀ _ hlogr.ne'] at this
    calc r ^ j ≤ r ^ hi := pow_le_pow_right₀ hr.le hj_le
      _ = Real.exp ((hi : ℝ) * Real.log r) := by rw [← Real.log_pow, Real.exp_log (pow_pos hr₀ hi)]
      _ ≤ Real.exp (Real.log (8 * X)) := Real.exp_le_exp.mpr hhi_le
      _ = 8 * X := Real.exp_log (by positivity)
  have hZ_le_p (p : ℕ) (hp : p ∈ (Finset.Ioc ⌊X / (Real.log X) ^ 4⌋₊ (8 * x)).filter Nat.Prime) : Z ≤ p := by
    have hp1 : X / (Real.log X) ^ 4 < (p : ℝ) := (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hZ_lt : (Z : ℝ) ≤ X / (Real.log X) ^ 4 := by
      have h1 : (Z : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have hsq : (Z : ℝ) ≤ ((Z ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) Z
        exact hsq.trans hzSq
      have h2 : X ^ (1 / 2 : ℝ) ≤ X / (Real.log X) ^ 4 := by
        rw [le_div_iff₀ (pow_pos hLogX 4)]
        have hlog45 : (Real.log X) ^ 4 ≤ (Real.log X) ^ 5 :=
          pow_le_pow_right₀ (by nlinarith [hr, hlogbig]) (by norm_num)
        calc X ^ (1 / 2 : ℝ) * (Real.log X) ^ 4
            ≤ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 5 := by gcongr
          _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) := by gcongr
          _ = X ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
          _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
          _ = X := Real.rpow_one X
      exact h1.trans h2
    exact_mod_cast (hZ_lt.trans_lt hp1).le
  have hcover_strip :
      (∑ p ∈ (Finset.Ioc ⌊X / (Real.log X) ^ 4⌋₊ (8 * x)).filter Nat.Prime,
        w.val X p * Real.log (p : ℝ)) ≤
      ∑ j ∈ J, ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        abs_observedTailPrimeWeight w X r (r ^ j) p := by
    let S := (Finset.Ioc ⌊X / (Real.log X) ^ 4⌋₊ (8 * x)).filter Nat.Prime
    have hPart (p : ℕ) (hp : p ∈ S) :
        w.val X p * Real.log (p : ℝ) = ∑ j ∈ J, abs_observedTailPrimeWeight w X r (r ^ j) p := by
      have hp_lo : r ^ (lo + 1) ≤ (p : ℝ) := by
        have hsub : lo + 1 = ⌊Real.log (X / (Real.log X) ^ 4) / Real.log r⌋₊ := by omega
        have hle : ((lo + 1 : ℕ) : ℝ) * Real.log r ≤ Real.log (X / (Real.log X) ^ 4) := by
          rw [hsub]
          have := mul_le_mul_of_nonneg_right
            (Nat.floor_le (div_nonneg (Real.log_nonneg (by nlinarith [hr, hA_ge1])) hlogr.le)) hlogr.le
          rwa [div_mul_cancel₀ _ hlogr.ne'] at this
        have h1 : r ^ (lo + 1) ≤ X / (Real.log X) ^ 4 := by
          rw [show r ^ (lo + 1) = Real.exp (((lo + 1 : ℕ) : ℝ) * Real.log r) by
                rw [← Real.log_pow, Real.exp_log (pow_pos hr₀ _)]]
          exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (div_pos hx0 (pow_pos hLogX 4)))
        exact h1.trans ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1).le
      have hp_hi : (p : ℝ) ≤ r ^ (hi + 1) := by
        have h1 : (p : ℝ) ≤ 8 * X := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          dsimp only [X]
          exact_mod_cast this
        have h2 : Real.log (8 * X) ≤ ((hi + 1 : ℕ) : ℝ) * Real.log r := by
          have := Nat.lt_floor_add_one (Real.log (8 * X) / Real.log r)
          have hmul := mul_le_mul_of_nonneg_right this.le hlogr.le
          rw [div_mul_cancel₀ _ hlogr.ne'] at hmul
          simpa [hi, Nat.cast_add, Nat.cast_one] using hmul
        have h3 : 8 * X ≤ r ^ (hi + 1) := by
          rw [show r ^ (hi + 1) = Real.exp (((hi + 1 : ℕ) : ℝ) * Real.log r) by
                rw [← Real.log_pow, Real.exp_log (pow_pos hr₀ _)]]
          exact (Real.exp_log (by positivity : (0 : ℝ) < 8 * X)).symm.le.trans (Real.exp_le_exp.mpr h2)
        exact h1.trans h3
      have hOne := LpfBaselineRootPhases.smooth_modulus_windows_Icc_cover hr hlo_hi hp_lo hp_hi
      calc w.val X p * Real.log (p : ℝ)
          = (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) * (w.val X p * Real.log (p : ℝ)) := by
            rw [hOne, one_mul]
        _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by unfold abs_observedTailPrimeWeight; ring
    calc _ = ∑ j ∈ J, ∑ p ∈ S, abs_observedTailPrimeWeight w X r (r ^ j) p := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl hPart
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          let Q := Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊
          have hPpos : 0 < r ^ j := pow_pos hr₀ j
          have hSum : (∑ p ∈ S, abs_observedTailPrimeWeight w X r (r ^ j) p) =
              ∑ p ∈ S.filter (fun p => p ∈ Q), abs_observedTailPrimeWeight w X r (r ^ j) p := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
            exact abs_observed_tail_prime_weight_zero_outside w X hPpos hr hr₂
              (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
          rw [hSum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
            abs_observed_tail_prime_weight_nonneg w trivial (by omega) trivial hr (r ^ j) p)
          intro p hp
          obtain ⟨hpS, hpQ⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpQ, (Finset.mem_filter.mp hpS).2, hZ_le_p p hpS⟩
  have hWin_j (j : ℕ) (hj : j ∈ J) :
      (∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        abs_observedTailPrimeWeight w X r (r ^ j) p) ≤
      X * (w.mass * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log X) +
        X ^ (-d) +
        C * w.mass * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
          (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ)) := by
    let P := r ^ j
    have hPl : X / (Real.log X) ^ 5 ≤ P := hP_lo j hj
    have hPh : P ≤ 8 * X := hP_hi j hj
    have hP1 : 1 ≤ P := by
      have h1 : 1 ≤ X / (Real.log X) ^ 5 := by
        rw [one_le_div (pow_pos hLogX 5)]
        exact h5.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 / 8 : ℝ) ≤ 1))
      exact h1.trans hPl
    have hP0 : 0 < P := zero_lt_one.trans_le hP1
    have hCut : ((Z ^ 2 : ℕ) : ℝ) ≤ P := by
      have h1 : X ^ (1 / 2 : ℝ) ≤ X / (Real.log X) ^ 5 := by
        rw [le_div_iff₀ (pow_pos hLogX 5)]
        calc X ^ (1 / 2 : ℝ) * (Real.log X) ^ 5
            ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) := by gcongr
          _ = X ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
          _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
          _ = X := Real.rpow_one X
      exact hzSq.trans (h1.trans hPl)
    have hTloc : abs_tailWindowTypeIDiscrepancy w X r P (w.mass * X) Z ≤ X ^ (1 - d) :=
      (abs_tail_window_typei_of_smooth_typei w hx0).trans (hTI P hPl hPh)
    have h1 := hW w trivial trivial (by omega) P (w.mass * X) (X ^ (1 - d)) hP1 hCut hXb hTloc
    have hU : (∫ t in (1 : ℝ)..r ^ 2, (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (P * t)) ≤
        (Real.log (8 * X) + 2 * Real.log r) * Real.log r := by
      refine (LpfBaselineRootPhases.smoothModulusWeight_weighted_log_mass_upper hr hP0).trans ?_
      have := Real.log_le_log hP0 hPh
      gcongr
    have hLogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hz2))
    have hl8_nn : 0 ≤ Real.log (8 * X) := Real.log_nonneg (by linarith)
    have hT1 : (w.mass * X) * (∫ t in (1 : ℝ)..r ^ 2, (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (P * t)) *
          (1 + ν) / Real.log (Z : ℝ) ≤
        X * (w.mass * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log X)) := by
      have hnum : (w.mass * X) * (∫ t in (1 : ℝ)..r ^ 2, (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (P * t)) * (1 + ν) ≤
          (w.mass * X) * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) := by gcongr
      have hden : (β / 2) * Real.log X ≤ Real.log (Z : ℝ) := hZlog
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      exact hdiv.trans_eq (by ring)
    have hT2 : X ^ (1 - d) = X * X ^ (-d) := by
      rw [show 1 - d = 1 + (-d) by ring, Real.rpow_add hx0, Real.rpow_one]
    have hT3 : C * (w.mass * X) * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
        X * (C * w.mass * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
          (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ)) := by
      have hlogP : Real.log P ≤ Real.log (8 * X) := Real.log_le_log hP0 hPh
      have hPneg : P ^ (-1 / 4 : ℝ) ≤ (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hx0 (pow_pos hLogX 5)) hPl (by norm_num)
      have hZpow : ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤ (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hzSq (by norm_num)
      have hlp_nn : 0 ≤ Real.log P := Real.log_nonneg hP1
      calc _ ≤ C * (w.mass * X) * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
              (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ) := by gcongr
        _ = _ := by ring
    rw [mul_add, mul_add]
    linarith [h1, hT1, hT2, hT3]
  refine hcover_strip.trans ?_
  calc _ ≤ ∑ _j ∈ J, (X * (w.mass * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log X) +
            X ^ (-d) +
            C * w.mass * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
              (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ))) := Finset.sum_le_sum hWin_j
    _ = X * ((J.card : ℝ) * (w.mass * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log X) +
            X ^ (-d) +
            C * w.mass * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
              (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ X * ((Real.log (16 * (Real.log X) ^ 4) / Real.log r + 3) *
            (w.mass * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log X) +
              X ^ (-d) +
              C * w.mass * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
                (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ))) := by
        have hBnn : 0 ≤ w.mass * ((Real.log (8 * X) + 2 * Real.log r) * Real.log r) * (1 + ν) / ((β / 2) * Real.log X) +
            X ^ (-d) +
            C * w.mass * (1 + Real.log (8 * X)) * (X / (Real.log X) ^ 5) ^ (-1 / 4 : ℝ) *
              (X ^ (1 / 2 : ℝ)) ^ (1 / 4 + 1 / 32 : ℝ) := by
          have hl8 : 0 ≤ Real.log (8 * X) := Real.log_nonneg (by linarith)
          positivity
        gcongr
    _ ≤ X * (η * (w.mass * Real.log X)) := mul_le_mul_of_nonneg_left hErr hx0.le
    _ = η * (w.mass * X * Real.log X) := by ring

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2500000 in
theorem abs_three_bands_and_strip_of_power (w : AbsCountFamily)
    (hI : 0 < w.mass) {r ν d : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (10 : ℝ) ^ 20) (hd : 0 < d)
    (hSave : ∀ᶠ x : ℕ in atTop, (3170 : ℝ) / 100000 < endpointRecursiveBlockSaving r x)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      abs_smoothRootTypeIDiscrepancy w x r P (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (abs_realRootWindowError w x (w.mass * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℕ in atTop,
      let M := w.mass * (x : ℝ) * Real.log (x : ℝ)
      let c := (x : ℝ) ^ (132301 / 100000 : ℝ)
      (∑ p ∈ (Finset.Ioc ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ x).filter Nat.Prime,
          w.val (x : ℝ) p * Real.log (p : ℝ)) ≤ (1 / 1000000) * M ∧
      absPrimeSum w x (fun p => (p : ℝ) ≤ c) ≤ (1 - 1 / 20000) * M := by
  have hν₀ : ν ≤ 1 / 10000000 := hν'.trans (by norm_num)
  have hνs : ν ≤ 1 / 1000 := hν'.trans (by norm_num)
  have hν'' : ν ≤ 1 / 100 := hν'.trans (by norm_num)
  have hνg : 4 * ν ≤ gridUnit switchingGridScale 1 := by
    norm_num [gridUnit, switchingGridScale]; linarith only [hν']
  let η : ℝ := 1 / 1000000
  let eG : ℝ := η / (2 * (((5 / 4 : ℝ) - 7 / 6 + 3) / Real.log r))
  have hη : 0 < η := by norm_num [η]
  have heG : 0 < eG := div_pos hη (mul_pos (by norm_num) (div_pos (by norm_num) (Real.log_pos hr)))
  let hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hTypeI_short : ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ 8 * x →
      abs_smoothRootTypeIDiscrepancy w x r P (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d) := by
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 3231 / 10000 by norm_num)).eventually_ge_atTop (8 : ℝ), hTypeI]
      with x hx10 h8 hTI
    intro P hPl hPh
    apply hTI P hPl
    have hx0 : 0 < x := by linarith
    calc P ≤ 8 * x := hPh
      _ ≤ x ^ (3231 / 10000 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]; gcongr
      _ = x ^ (13231 / 10000 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hStrip_all := abs_short_prime_strip_upper w hI hr hr₂ hν hν'' hd (show 0 < η / 3 by positivity) hTypeI_short
  have hStrip_init : ∀ᶠ x : ℕ in atTop,
      absPrimeSum w x (fun p => p ≤ 8 * x) ≤ (η / 3) * (w.mass * (x : ℝ) * Real.log (x : ℝ)) := by
    filter_upwards [eventually_gt_atTop (10 : ℕ), hStrip_all] with x hx10 hS
    refine le_trans ?_ hS
    unfold absPrimeSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (w.nonneg _ _) (Real.log_natCast_nonneg k))
    intro p hp
    simp only [LpfBaselineRootPhases.primeModuli, Finset.mem_filter] at hp
    obtain ⟨hpI, hpP, hp8⟩ := hp
    have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
    have hlog1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
      have : Real.exp 1 ≤ (x : ℝ) := by
        have hx10R : (10 : ℝ) < (x : ℝ) := by exact_mod_cast hx10
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by linarith)).mpr this
    have hfl_le : ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ ≤ x :=
      Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg x) (one_le_pow₀ hlog1))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hfl_le (Finset.mem_Ioc.mp hpI).1, hp8⟩, hpP⟩
  have hTypeI' : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      abs_smoothRootTypeIDiscrepancy w x r (x ^ α) (w.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d) := by
    filter_upwards [eventually_ge_atTop (10 : ℝ), hTypeI] with x hx10 hTI
    intro α hα
    have hx1 : 1 ≤ x := by linarith
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    apply hTI (x ^ α)
    · exact (div_le_self (by linarith) (one_le_pow₀ hlog1)).trans
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hα.1)
    · exact Real.rpow_le_rpow_of_exponent_le hx1 (hα.2.trans (by norm_num))
  have hEarly := abs_early_prime_band_of_uniform_analytic_power w trivial trivial hr hr₂ hν
    (hν'.trans (by norm_num)) hd hη hI hTypeI' hTypeII hStrip_init
  have hGrid := (eventually_all_finset (Finset.range 256)).2 (fun i hi =>
    abs_recursive_grid_observed_window_saving w trivial trivial hr hr₂ hd hν hνs hνg heG hI
      hTypeI' hTypeII (Finset.mem_range.mp hi))
  have hTypeINat : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (5 / 4 : ℝ) →
      abs_smoothRootTypeIDiscrepancy w (x : ℝ) r P (w.mass * (x : ℝ)) ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊ ≤ (x : ℝ) * (x : ℝ) ^ (-d) := by
    filter_upwards [eventually_gt_atTop (10 : ℕ), hCast.eventually hTypeI] with x hx h
    intro P hP hUP
    have hx₁ : (10 : ℝ) < x := by exact_mod_cast hx
    have hlog1 : 1 ≤ Real.log (x : ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    exact (h P ((div_le_self (by linarith) (one_le_pow₀ hlog1)).trans hP)
      (hUP.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))).trans_eq (by
        rw [show 1 - d = 1 + (-d) by ring, Real.rpow_add (by linarith), Real.rpow_one])
  have hSix : ∀ᶠ x : ℝ in atTop, abs_SixthBranchTypeII w x (w.mass * x) ν (x ^ (1 - d)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hTypeII] with x hx h
    exact abs_sixth_branch_typeII_of_common_source w hx hν.le (hνs.trans (by norm_num)) h
  have hMiddle := abs_middle_prime_band_of_uniform_typeI_typeII_and_grid w trivial trivial hI hr hr₂
    hν hν' hd hη (fun x => x ^ (-d)) (tendsto_rpow_neg_atTop hd) hTypeINat hSix hGrid
  have hTypeITail : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (132301 / 100000 : ℝ) →
      abs_tailWindowTypeIDiscrepancy w (x : ℝ) r P (w.mass * (x : ℝ)) ⌊(x : ℝ) ^ ((1 / 2 - ν) / 2)⌋₊ ≤ (x : ℝ) * (x : ℝ) ^ (-d) := by
    filter_upwards [eventually_gt_atTop (10 : ℕ), hCast.eventually hTypeI] with x hx h
    intro P hP hUP
    have hx₁ : (10 : ℝ) < x := by exact_mod_cast hx
    have hlog1 : 1 ≤ Real.log (x : ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    refine (abs_tail_window_typei_of_smooth_typei w (by linarith)).trans ((h P
      ((div_le_self (by linarith) (one_le_pow₀ hlog1)).trans hP)
      (hUP.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))).trans_eq ?_)
    rw [show 1 - d = 1 + (-d) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  have hTail := abs_tail_prime_mass_of_uniform_typeI w trivial trivial hI hr hr₂ hν hν'' hη
    (fun x => x ^ (-d)) (tendsto_rpow_neg_atTop hd) hTypeITail
  filter_upwards [eventually_gt_atTop (1 : ℕ), hSave, hStrip_all, hEarly, hMiddle, hTail]
    with x hx hsave hS hA hB hC
  intro M c
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx.le
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hI.le (Nat.cast_nonneg _)) (Real.log_nonneg hx₁)
  constructor
  · refine le_trans ?_ (hS.trans (mul_le_mul_of_nonneg_right (by unfold η; norm_num : η / 3 ≤ 1 / 1000000) hM))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (w.nonneg _ _) (Real.log_natCast_nonneg k))
    intro p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hpI).1, (Finset.mem_Ioc.mp hpI).2.trans (by omega)⟩, hpP⟩
  · let a := (x : ℝ) ^ (7 / 6 : ℝ)
    let b := (x : ℝ) ^ (5 / 4 : ℝ)
    have ha : a ≤ b := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
    have hb : b ≤ c := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
    have hSplit₁ := absPrimeSum_partition w x (fun p => (p : ℝ) ≤ c) (fun p => (p : ℝ) ≤ b)
    have hSplit₂ := absPrimeSum_partition w x (fun p => (p : ℝ) ≤ b) (fun p => (p : ℝ) ≤ a)
    have hLeft {p : ℕ} : ((p : ℝ) ≤ c ∧ (p : ℝ) ≤ b) ↔ (p : ℝ) ≤ b := ⟨fun h => h.2, fun h => ⟨h.trans hb, h⟩⟩
    have hMid {p : ℕ} : ((p : ℝ) ≤ b ∧ (p : ℝ) ≤ a) ↔ (p : ℝ) ≤ a := ⟨fun h => h.2, fun h => ⟨h.trans ha, h⟩⟩
    have h12 (z : ℝ) : (fun p : ℕ => (p : ℝ) ≤ z ∧ ¬(p : ℝ) ≤ a) = (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ z) := by
      funext p; exact propext (by rw [not_le]; exact and_comm)
    have h13 : (fun p : ℕ => (p : ℝ) ≤ c ∧ ¬(p : ℝ) ≤ b) = (fun p : ℕ => b < (p : ℝ) ∧ (p : ℝ) ≤ c) := by
      funext p; exact propext (by rw [not_le]; exact and_comm)
    simp only [hLeft, h13] at hSplit₁
    simp only [hMid, h12] at hSplit₂
    rw [hSplit₁, hSplit₂]
    let err : ℝ := 46 * ν + η
    have herr_lt : err < 1 / 300000 := by unfold err η; linarith only [hν']
    have hA' : absPrimeSum w x (fun p => (p : ℝ) ≤ a) ≤
        (1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 + err) * M := by
      refine hA.trans (mul_le_mul_of_nonneg_right ?_ hM); unfold err; linarith
    have hB' : absPrimeSum w x (fun p => a < (p : ℝ) ∧ (p : ℝ) ≤ b) ≤
        (29 / 72 - 5979 / 100000 - endpointRecursiveBlockSaving r x + err) * M := by
      refine hB.trans (mul_le_mul_of_nonneg_right ?_ hM); unfold err; linarith only [hν]
    have hC' : absPrimeSum w x (fun p => b < (p : ℝ) ∧ (p : ℝ) ≤ c) ≤
        (2 * ((132301 / 100000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + err) * M := by
      refine hC.trans (mul_le_mul_of_nonneg_right ?_ hM); unfold err; linarith only [hν]
    refine (add_le_add (add_le_add hA' hB') hC').trans ?_
    have hCoeff := full_fourth_band_budget hsave herr_lt
    simpa only [add_mul] using mul_le_mul_of_nonneg_right hCoeff hM

end Conjectures.QuadraticPrimes.RedAForcedSieve
end

/-! === Part4_ClassTypeI.lean === -/

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff MatrixGroups Topology ComplexConjugate
open Finset MeasureTheory MeasureTheory.Measure Set Filter Matrix
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

namespace Conjectures.QuadraticPrimes.RedAForcedClass

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

local instance : Countable SL2Z := by
  let _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

def realHeegnerMatrix (g : SL2Z) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g

def gramCongruenceCoordinates (g : SL2Z) : ℤ × ℤ :=
  (gramMatrix g 1 1, gramMatrix g 0 1)

def castCongruenceCoordinates (p : ℕ × ℤ) : ℤ × ℤ := ((p.1 : ℤ), p.2)

/-! ## Section 4: Class-restricted Type I automorphic power saving -/

theorem periodized_reference_envelope_eq_sum_class (q : ℕ) {R : ℝ} (x y : RealSL2) :
    periodizedReferenceEnvelope q R (x, y) =
      ∑' γ : CongruenceSubgroup.Gamma0 q, dyadicReferenceSmoothEnvelope R (x⁻¹ * gamma0RealMatrix q γ * y) := by
  simp only [periodizedReferenceEnvelope, centeredAutomorphicKernel, sub_zero, ← Complex.ofReal_tsum,
    Complex.ofReal_re]

theorem periodized_reference_envelope_nonneg (q : ℕ) {R : ℝ} (hR : 1 ≤ R) (p : RealSL2 × RealSL2) :
    0 ≤ periodizedReferenceEnvelope q R p := by
  rcases p with ⟨x, y⟩
  rw [periodized_reference_envelope_eq_sum_class]
  exact tsum_nonneg fun γ => (dyadic_reference_smooth_envelope_properties hR).2.2 _ |>.1

theorem finitePointReferenceEnergy_nonneg {ι : Type*} (q : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (I : Finset ι) (x : ι → RealSL2) (a : ι → ℂ) :
    0 ≤ finitePointReferenceEnergy q R I x a := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (periodized_reference_envelope_nonneg q hR _)

theorem finitePointReferenceEnergy_subset_le {ι : Type*} (q : ℕ) {R : ℝ} (hR : 1 ≤ R)
    {I J : Finset ι} (hIJ : I ⊆ J) (x : ι → RealSL2) (a : ι → ℂ) :
    finitePointReferenceEnergy q R I x a ≤ finitePointReferenceEnergy q R J x a := by
  unfold finitePointReferenceEnergy
  calc ∑ i ∈ I, ∑ j ∈ I, ‖a i‖ * ‖a j‖ * periodizedReferenceEnvelope q R (x i, x j)
      ≤ ∑ i ∈ I, ∑ j ∈ J, ‖a i‖ * ‖a j‖ * periodizedReferenceEnvelope q R (x i, x j) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg hIJ fun j _ _ =>
          mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (periodized_reference_envelope_nonneg q hR _)
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, ‖a i‖ * ‖a j‖ * periodizedReferenceEnvelope q R (x i, x j) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i _ _ =>
          Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (periodized_reference_envelope_nonneg q hR _)

/-! ## Residue-class invariance on Gamma0(N) root cosets -/

def classDiagFrame (r : ℝ) (hr : 0 < r) : RealSL2 :=
  ⟨!![Real.sqrt r, 0; 0, (Real.sqrt r)⁻¹], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne']⟩

def classRootTrans {q : ℕ} (r : Fin q) : SL2Z := lowerTranslation (r.val : ℤ)

theorem classRootTrans_inv {q : ℕ} (r : Fin q) :
    (classRootTrans r)⁻¹ = lowerTranslation (-(r.val : ℤ)) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [classRootTrans, lowerTranslation, Matrix.mul_apply, Fin.sum_univ_two]

def classTypeIHalfPlaneWindow (W w : ℝ → ℂ) (Y : ℝ) (z : UpperHalfPlane) : ℂ :=
  W (z.im⁻¹) * w ((z.re / z.im) / Y)

def classTypeIFrameWindow (W w : ℝ → ℂ) (Y : ℝ) (g : RealSL2) : ℂ :=
  classTypeIHalfPlaneWindow W w Y (g • UpperHalfPlane.I)

def classTypeINormalizedBump (r : ℝ) (w : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 then (smoothModulusWeight r (1 / p.2) : ℂ) * w (p.1 / p.2) else 0

def classTypeINormalizedLogBump (r : ℝ) (w : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) : ℂ :=
  (-(Real.log p.2) : ℂ) * classTypeINormalizedBump r w p

def classTypeILogWeight (r P : ℝ) (q₀ : ℕ) (t : ℝ) : ℂ :=
  (smoothModulusWeight r (t / ((q₀ : ℝ) * P)) : ℂ) * (Real.log (t / (q₀ : ℝ)) : ℂ)

theorem classTypeILogWeight_apply_mul (r P : ℝ) {q₀ : ℕ} (hq₀ : 0 < q₀) (k : ℕ) :
    classTypeILogWeight r P q₀ (((q₀ * k : ℕ) : ℝ)) = (fsixWindowWeight r P k : ℂ) := by
  have hqR : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
  unfold classTypeILogWeight fsixWindowWeight
  rw [Complex.ofReal_mul, Nat.cast_mul]
  have h1 : (q₀ : ℝ) * (k : ℝ) / ((q₀ : ℝ) * P) = (k : ℝ) / P := by
    field_simp [hqR]
  have h2 : (q₀ : ℝ) * (k : ℝ) / (q₀ : ℝ) = (k : ℝ) := by
    field_simp [hqR]
  rw [h1, h2]

theorem class_typeI_frame_window_after_unskew {P Y : ℝ} {q₀ : ℕ}
    (hP : 0 < P) (hY : 0 < Y) (hq₀ : 0 < q₀) (r : ℝ) (w : 𝓢(ℝ, ℂ)) (g : RealSL2) :
    let P' := (q₀ : ℝ) * P
    let D := classDiagFrame (Y / P') (div_pos hY (mul_pos (by exact_mod_cast hq₀) hP))
    let z := g • UpperHalfPlane.I
    let p := (z.re, Y * z.im)
    classTypeIFrameWindow (classTypeILogWeight r P q₀) w Y (D * g) =
      (Real.log P : ℂ) * classTypeINormalizedBump r w p + classTypeINormalizedLogBump r w p := by
  intro P' D z p
  have hqR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hP' : 0 < P' := mul_pos hqR hP
  let R := Y / P'
  have hR : 0 < R := div_pos hY hP'
  have hDiag : (↑(D • z) : ℂ) = (R : ℂ) * (z : ℂ) := by
    have hD := UpperHalfPlane.coe_specialLinearGroup_apply D z
    rw [hD]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    change ((Real.sqrt R : ℂ) * (z : ℂ) + (0 : ℝ)) /
        ((0 : ℝ) * (z : ℂ) + ((Real.sqrt R)⁻¹ : ℝ)) = _
    simp only [Complex.ofReal_zero, Complex.ofReal_inv, zero_mul, add_zero, zero_add]
    calc _ = ((Real.sqrt R : ℂ) * (Real.sqrt R : ℂ)) * (z : ℂ) := by rw [div_inv_eq_mul]; ring
      _ = _ := by rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hR.le]
  have hx : (D • z).re = R * z.re := by
    change (↑(D • z) : ℂ).re = R * (z : ℂ).re
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re hDiag
  have hy : (D • z).im = R * z.im := by
    change (↑(D • z) : ℂ).im = R * (z : ℂ).im
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using congrArg Complex.im hDiag
  have hp2 : 0 < p.2 := mul_pos hY z.im_pos
  have hV : 1 / p.2 = (D • z).im⁻¹ / P' := by
    rw [hy]; dsimp only [R, p]; field_simp [hP'.ne', hY.ne', z.im_pos.ne']
  have hU : p.1 / p.2 = ((D • z).re / (D • z).im) / Y := by
    rw [hx, hy]; dsimp only [R, p]; field_simp [hP'.ne', hY.ne', z.im_pos.ne']
  have hQ : (D • z).im⁻¹ / (q₀ : ℝ) = P / p.2 := by
    rw [hy]; dsimp only [R, P', p]; field_simp [hP.ne', hY.ne', hqR.ne', z.im_pos.ne']
  have hLog : Real.log ((D • z).im⁻¹ / (q₀ : ℝ)) = Real.log P - Real.log p.2 := by
    rw [hQ, Real.log_div hP.ne' hp2.ne']
  unfold classTypeIFrameWindow classTypeIHalfPlaneWindow classTypeILogWeight
  rw [mul_smul]
  change (smoothModulusWeight r ((D • z).im⁻¹ / P') : ℂ) *
      (Real.log ((D • z).im⁻¹ / (q₀ : ℝ)) : ℂ) * w (((D • z).re / (D • z).im) / Y) = _
  rw [← hV, ← hU, hLog]
  simp only [classTypeINormalizedLogBump, classTypeINormalizedBump, ite_eq_left hp2,
    Complex.ofReal_sub]
  ring

theorem gram_offdiag_mod_of_root_coset {N : ℕ} (hN : 0 < N)
    {r : Fin N} (hr : r ∈ quadraticRoots N) {g : SL2Z}
    (hg : g * lowerTranslation (-(r.val : ℤ)) ∈ CongruenceSubgroup.Gamma0 N) :
    (N : ℤ) ∣ gramMatrix g 0 1 - (r.val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hgam : ((g.val * (lowerTranslation (-(r.val : ℤ))).val) 1 0 : ZMod N) = 0 :=
    CongruenceSubgroup.Gamma0_mem.mp hg
  have hg10 : (g 1 0 : ZMod N) = (g 1 1 : ZMod N) * (r.val : ZMod N) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, lowerTranslation, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast] at hgam
    linear_combination hgam
  have hdetZ : (g 0 0 : ℤ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h0 := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at h0
    exact h0
  have hdet : (g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) hdetZ
    simpa using this
  have hrZ : (N : ℤ) ∣ (r.val : ℤ) ^ 2 + 1 := (Finset.mem_filter.mp hr).2
  have hrmod : (r.val : ZMod N) ^ 2 + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((r.val : ℤ) ^ 2 + 1) N).mpr hrZ
    simpa using this
  have hgram : (gramMatrix g 0 1 : ZMod N) =
      (g 0 0 : ZMod N) * (g 1 0 : ZMod N) + (g 0 1 : ZMod N) * (g 1 1 : ZMod N) := by
    simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Int.cast_sub, Int.cast_natCast, hgram]
  rw [hg10] at hdet ⊢
  linear_combination (r.val : ZMod N) * hdet + (g 0 1 : ZMod N) * (g 1 1 : ZMod N) * hrmod

theorem gram_bottom_pos_class (g : SL2Z) : 0 < gramMatrix g 1 1 := by
  have h1 : gramMatrix g 1 1 = g 1 0 ^ 2 + g 1 1 ^ 2 := by
    simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h0 := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at h0
    exact h0
  have hne : ¬ (g 1 0 = 0 ∧ g 1 1 = 0) := by
    rintro ⟨h0, h1'⟩
    rw [h0, h1'] at hdet
    norm_num at hdet
  rw [h1]
  rcases eq_or_ne (g 1 0) 0 with h0 | h0
  · have h1' : g 1 1 ≠ 0 := fun hc => hne ⟨h0, hc⟩
    have : 0 < g 1 1 ^ 2 := sq_pos_of_ne_zero h1'
    linarith [sq_nonneg (g 1 0)]
  · have : 0 < g 1 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (g 1 1)]

theorem class_gamma0_frame_covolume_pos (q : ℕ) [NeZero q] :
    0 < (realSL2FrameHaar (gamma0FrameDomain q)).toReal := by
  let _ := gamma0_frame_action q
  let _ : SMulInvariantMeasure (CongruenceSubgroup.Gamma0 q) RealSL2 realSL2FrameHaar :=
    ⟨fun g _ h =>
      (measurePreserving_mul_left realSL2FrameHaar (gamma0RealMatrix q g)).measure_preimage h.nullMeasurableSet⟩
  obtain ⟨hD, hFin⟩ := gamma0_frame_fundamental_domain q
  exact ENNReal.toReal_pos
    (IsFundamentalDomain.measure_ne_zero (by exact NeZero.ne realSL2FrameHaar) hD) hFin.ne

theorem class_compact_periodization_summable (q : ℕ) {W : RealSL2 → ℂ} (hW : HasCompactSupport W)
    (x y : RealSL2) :
    Summable (fun γ : CongruenceSubgroup.Gamma0 q => W (x⁻¹ * gamma0RealMatrix q γ * y)) := by
  obtain ⟨S, hS⟩ := compact_group_kernel_finitely_supported (gamma0RealMatrix q) (gamma0_real_closed_embedding q)
    hW (isCompact_singleton (x := x)) (isCompact_singleton (x := y))
  exact summable_of_ne_finset_zero (s := S) fun γ hγ => hS x (by simp) y (by simp) γ hγ

theorem class_centered_frame_test_lc (q : ℕ) (c : ℂ) {U V : RealSL2 → ℂ}
    (hUC : Continuous U) (hUS : HasCompactSupport U)
    (hVC : Continuous V) (hVS : HasCompactSupport V) (p : RealSL2 × RealSL2) :
    centeredFrameTestKernel q (fun g => c * U g + V g) p =
      c * centeredFrameTestKernel q U p + centeredFrameTestKernel q V p := by
  have hU := hUC.integrable_of_hasCompactSupport (μ := realSL2FrameHaar) hUS
  have hV := hVC.integrable_of_hasCompactSupport (μ := realSL2FrameHaar) hVS
  have hS := class_compact_periodization_summable q hUS p.1 p.2
  have hT := class_compact_periodization_summable q hVS p.1 p.2
  unfold centeredFrameTestKernel centeredAutomorphicKernel
  rw [(hS.mul_left c).tsum_add hT, tsum_mul_left, integral_add (hU.const_mul c) hV, integral_const_mul]
  ring

theorem class_finite_sum_eq_subgroup_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {q : ℕ} (S : Finset SL2Z) (hS : ∀ g ∈ S, g ∈ CongruenceSubgroup.Gamma0 q)
    (F : SL2Z → E) (hZero : ∀ γ : CongruenceSubgroup.Gamma0 q, γ.val ∉ S → F γ.val = 0) :
    (∑ g ∈ S, F g) = ∑' γ : CongruenceSubgroup.Gamma0 q, F γ.val := by
  let S' : Finset (CongruenceSubgroup.Gamma0 q) := S.attach.map
    ⟨fun x : {g // g ∈ S} => (⟨x.1, hS x.1 x.2⟩ : CongruenceSubgroup.Gamma0 q),
      fun a b h => Subtype.ext (congrArg (fun z : CongruenceSubgroup.Gamma0 q => (z : SL2Z)) h)⟩
  rw [tsum_eq_sum (s := S')]
  · rw [Finset.sum_map]
    exact (Finset.sum_attach S F).symm
  · intro γ hγ
    apply hZero γ
    intro hmem
    apply hγ
    exact Finset.mem_map.mpr ⟨⟨γ.val, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

theorem class_typeI_single_window_automorphic_sum {q₀ r₀ d : ℕ}
    (hq₀ : 0 < q₀) (hd : 0 < d) (hr₀ : r₀ < q₀)
    (T_k : Finset ℕ) (hTk : ∀ k ∈ T_k, 0 < k ∧ d ∣ k) (S : Finset ℤ)
    (W : ℝ → ℂ) (w : 𝓢(ℝ, ℂ)) {Y : ℝ} (hY : 0 < Y)
    (hS : ∀ n ∉ S, w ((n : ℝ) / Y) = 0)
    (hW : ∀ k : ℕ, 0 < k → d ∣ k → k ∉ T_k → W (((q₀ * k : ℕ) : ℝ)) = 0) :
    4 * (∑ k ∈ T_k, W (((q₀ * k : ℕ) : ℝ)) * classSmoothedCount q₀ r₀ w Y k) =
      ∑ r ∈ branchRoots q₀ r₀ d,
        ∑' γ : CongruenceSubgroup.Gamma0 (q₀ * d),
          classTypeIFrameWindow W w Y (realHeegnerMatrix (γ.val * classRootTrans r)) := by
  let N := q₀ * d
  have hN : 0 < N := Nat.mul_pos hq₀ hd
  let T : Finset ℕ := T_k.image (fun k => q₀ * k)
  let B : Finset (ℕ × ℤ) := (T ×ˢ S).filter (fun p => (q₀ : ℤ) ∣ p.2 - (r₀ : ℤ) ∧ (p.1 : ℤ) ∣ p.2 ^ 2 + 1)
  have hB (p : ℕ × ℤ) (hp : p ∈ B) : 0 < p.1 ∧ (p.1 : ℤ) ∣ p.2 ^ 2 + 1 := by
    obtain ⟨hpTS, _, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hpTS).1
    exact ⟨heq ▸ Nat.mul_pos hq₀ (hTk k hk).1, hdvd⟩
  obtain ⟨L, hL, hWsum⟩ := weighted_quadratic_congruence_gram_sum B hB
  let F_pair (p : ℤ × ℤ) : ℂ := W (p.1 : ℝ) * w ((p.2 : ℝ) / Y)
  have hPairs : (∑ p ∈ B, F_pair (castCongruenceCoordinates p)) =
      ∑ k ∈ T_k, W (((q₀ * k : ℕ) : ℝ)) * classSmoothedCount q₀ r₀ w Y k := by
    unfold B
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq₀ h)]
    apply Finset.sum_congr rfl
    intro k _
    have hsc : classSmoothedCount q₀ r₀ w Y k =
        ∑ n ∈ S, if (q₀ : ℤ) ∣ n - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / Y) else 0 := by
      unfold classSmoothedCount
      exact (tsum_eq_sum (s := S) (fun n hn => by simp [hS n hn])).trans
        (Finset.sum_congr rfl fun n _ => by push_cast; rfl)
    rw [hsc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold F_pair castCongruenceCoordinates
    simp only [Int.cast_natCast]
    split_ifs <;> simp
  have hLevel (g : SL2Z) (hg : g ∈ L) : (N : ℤ) ∣ gramMatrix g 1 1 := by
    obtain ⟨p, hp, he⟩ := (hL g).mp hg
    have hpT : p.1 ∈ T := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hpT
    have hNdvd : N ∣ p.1 := hkeq ▸ mul_dvd_mul_left q₀ (hTk k hk).2
    have hw : (p.1 : ℤ) = gramMatrix g 1 1 := congrArg Prod.fst he
    rw [← hw]
    exact_mod_cast hNdvd
  have hLmod (g : SL2Z) (hg : g ∈ L) : (q₀ : ℤ) ∣ gramMatrix g 0 1 - (r₀ : ℤ) := by
    obtain ⟨p, hp, he⟩ := (hL g).mp hg
    have hmod := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hw : p.2 = gramMatrix g 0 1 := congrArg Prod.snd he
    rwa [← hw]
  have hcoset := gram_quadratic_root_coset_sum hN L hLevel (F_pair ∘ gramCongruenceCoordinates)
  have hstart : 4 * (∑ k ∈ T_k, W (((q₀ * k : ℕ) : ℝ)) * classSmoothedCount q₀ r₀ w Y k) =
      ∑ r ∈ quadraticRoots N,
        ∑ g ∈ (L.filter fun g => g * lowerTranslation (-(r.val : ℤ)) ∈ CongruenceSubgroup.Gamma0 N).map
            (Equiv.mulRight (lowerTranslation (-(r.val : ℤ)))).toEmbedding,
          F_pair (gramCongruenceCoordinates (g * (lowerTranslation (-(r.val : ℤ)))⁻¹)) := by
    rw [← hPairs]
    exact (hWsum F_pair).symm.trans hcoset
  rw [hstart]
  have hsub_branch : branchRoots q₀ r₀ d ⊆ quadraticRoots N := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (mem_branchRoots.mp hr).1⟩
  have hdrop :
      (∑ r ∈ quadraticRoots N,
        ∑ g ∈ (L.filter fun g => g * lowerTranslation (-(r.val : ℤ)) ∈ CongruenceSubgroup.Gamma0 N).map
            (Equiv.mulRight (lowerTranslation (-(r.val : ℤ)))).toEmbedding,
          F_pair (gramCongruenceCoordinates (g * (lowerTranslation (-(r.val : ℤ)))⁻¹))) =
      ∑ r ∈ branchRoots q₀ r₀ d,
        ∑ g ∈ (L.filter fun g => g * lowerTranslation (-(r.val : ℤ)) ∈ CongruenceSubgroup.Gamma0 N).map
            (Equiv.mulRight (lowerTranslation (-(r.val : ℤ)))).toEmbedding,
          F_pair (gramCongruenceCoordinates (g * (lowerTranslation (-(r.val : ℤ)))⁻¹)) := by
    symm
    apply Finset.sum_subset hsub_branch
    intro r hrQ hrB
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨hhL, hhG⟩ := Finset.mem_filter.mp hh
    have hdivN := gram_offdiag_mod_of_root_coset hN hrQ hhG
    have hdivQ : (q₀ : ℤ) ∣ gramMatrix h 0 1 - (r.val : ℤ) :=
      (by exact_mod_cast dvd_mul_right q₀ d : (q₀ : ℤ) ∣ (N : ℤ)).trans hdivN
    have hdivR := hLmod h hhL
    have hsub : (q₀ : ℤ) ∣ (r.val : ℤ) - (r₀ : ℤ) := by
      have := dvd_sub hdivR hdivQ
      have heq : (gramMatrix h 0 1 - (r₀ : ℤ)) - (gramMatrix h 0 1 - (r.val : ℤ)) =
          (r.val : ℤ) - (r₀ : ℤ) := by ring
      rwa [heq] at this
    have hmod : r.val % q₀ = r₀ := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((r.val : ℤ) - (r₀ : ℤ)) q₀).mpr hsub
      have hEq : (r.val : ZMod q₀) = (r₀ : ZMod q₀) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at hz
        exact hz
      haveI : NeZero q₀ := ⟨hq₀.ne'⟩
      have hval := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr₀] at hval
    have hmemB : r ∈ branchRoots q₀ r₀ d :=
      mem_branchRoots.mpr ⟨(Finset.mem_filter.mp hrQ).2, by rw [hmod, Nat.mod_eq_of_lt hr₀]⟩
    exact False.elim (hrB hmemB)
  rw [hdrop]
  apply Finset.sum_congr rfl
  intro r hrB
  have hrQ : r ∈ quadraticRoots N := hsub_branch hrB
  let R := classRootTrans r
  let C_r := (L.filter fun g => g * lowerTranslation (-(r.val : ℤ)) ∈ CongruenceSubgroup.Gamma0 N).map
    (Equiv.mulRight (lowerTranslation (-(r.val : ℤ)))).toEmbedding
  have hRinv : (lowerTranslation (-(r.val : ℤ)))⁻¹ = R := by
    rw [← classRootTrans_inv r, inv_inv]
  let F_mat (g : SL2Z) : ℂ := classTypeIFrameWindow W w Y (realHeegnerMatrix (g * R))
  have hmemG (g : SL2Z) (hg : g ∈ C_r) : g ∈ CongruenceSubgroup.Gamma0 N := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hg
    exact (Finset.mem_filter.mp hh).2
  have hZero (γ : CongruenceSubgroup.Gamma0 N) (hγ : γ.val ∉ C_r) : F_mat γ.val = 0 := by
    let t := γ.val * R
    let m := (gramMatrix t 1 1).toNat
    let n := gramMatrix t 0 1
    have hmZ : (m : ℤ) = gramMatrix t 1 1 := Int.toNat_of_nonneg (gram_bottom_pos_class t).le
    have hmpos : 0 < m := by
      have : (0 : ℤ) < (m : ℤ) := by rw [hmZ]; exact gram_bottom_pos_class t
      exact_mod_cast this
    have hcos : t * lowerTranslation (-(r.val : ℤ)) ∈ CongruenceSubgroup.Gamma0 N := by
      dsimp only [t]
      rw [← classRootTrans_inv r, mul_assoc, mul_inv_cancel, mul_one]
      exact γ.property
    have hNdvd_t : (N : ℤ) ∣ gramMatrix t 1 1 := by
      have hR_gram : gramMatrix R 1 1 = (r.val : ℤ) ^ 2 + 1 := by
        simp [R, classRootTrans, lowerTranslation, gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
      exact (gram_bottom_dvd_iff γ.property).mpr (hR_gram ▸ (Finset.mem_filter.mp hrQ).2)
    have hNdvd_m : N ∣ m := by
      have : (N : ℤ) ∣ (m : ℤ) := by rwa [hmZ]
      exact_mod_cast this
    obtain ⟨k, hk_eq⟩ := dvd_trans (dvd_mul_right q₀ d) hNdvd_m
    have hkpos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
      rw [hk0, mul_zero] at hk_eq
      omega
    have hdk : d ∣ k := by
      obtain ⟨j, hj⟩ := hNdvd_m
      refine ⟨j, ?_⟩
      have : q₀ * k = q₀ * (d * j) := by rw [← hk_eq, hj]; dsimp only [N]; ring
      exact Nat.eq_of_mul_eq_mul_left hq₀ this
    have hmod_n : (q₀ : ℤ) ∣ n - (r₀ : ℤ) := by
      have h1 : (q₀ : ℤ) ∣ n - (r.val : ℤ) :=
        (by exact_mod_cast dvd_mul_right q₀ d : (q₀ : ℤ) ∣ (N : ℤ)).trans
          (gram_offdiag_mod_of_root_coset hN hrQ hcos)
      have h2 : (q₀ : ℤ) ∣ (r.val : ℤ) - (r₀ : ℤ) := by
        have hm := (mem_branchRoots.mp hrB).2
        have hme : r.val % q₀ = r₀ := by
          change r.val % q₀ = r₀ % q₀ at hm
          rwa [Nat.mod_eq_of_lt hr₀] at hm
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
        have : NeZero q₀ := ⟨hq₀.ne'⟩
        exact (ZMod.natCast_eq_natCast_iff' r.val r₀ q₀).mpr (by rw [hme, Nat.mod_eq_of_lt hr₀])
      have h3 := dvd_add h1 h2
      have heq : (n - (r.val : ℤ)) + ((r.val : ℤ) - (r₀ : ℤ)) = n - (r₀ : ℤ) := by ring
      rwa [heq] at h3
    have hdet_t : gramMatrix t 0 0 * (m : ℤ) - n ^ 2 = 1 := by
      rw [hmZ]
      have hd1 : (gramMatrix t).det = 1 := by
        unfold gramMatrix
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe t, mul_one]
      have hsym : gramMatrix t 1 0 = gramMatrix t 0 1 := by
        simp [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      simpa only [n, Matrix.det_fin_two, hsym, ← pow_two] using hd1
    have hmdvd : (m : ℤ) ∣ n ^ 2 + 1 := ⟨gramMatrix t 0 0, by rw [mul_comm (m : ℤ)]; linarith only [hdet_t]⟩
    have htNotL : t ∉ L := by
      intro htL
      apply hγ
      refine Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨htL, hcos⟩, ?_⟩
      change t * lowerTranslation (-(r.val : ℤ)) = γ.val
      dsimp only [t]
      rw [← classRootTrans_inv r, mul_assoc, mul_inv_cancel, mul_one]
    have hCut : ¬ (k ∈ T_k ∧ n ∈ S) := by
      rintro ⟨hkT, hnS⟩
      apply htNotL
      apply (hL t).mpr
      refine ⟨(m, n), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨k, hkT, hk_eq.symm⟩, hnS⟩, hmod_n, hmdvd⟩, ?_⟩
      exact Prod.ext hmZ rfl
    have hmR : (m : ℝ) = (gramMatrix t 1 1 : ℝ) := by exact_mod_cast hmZ
    have hEqGram : classTypeIFrameWindow W w Y (realHeegnerMatrix t) =
        W (gramMatrix t 1 1 : ℝ) * w ((gramMatrix t 0 1 : ℝ) / Y) :=
      typeI_frame_window_eq_gram W w Y t
    change classTypeIFrameWindow W w Y (realHeegnerMatrix t) = 0
    rw [hEqGram, ← hmR, hk_eq]
    by_cases hkT : k ∈ T_k
    · rw [hS n (fun hnS => hCut ⟨hkT, hnS⟩), mul_zero]
    · rw [hW k hkpos hdk hkT, zero_mul]
  rw [← class_finite_sum_eq_subgroup_tsum C_r hmemG F_mat hZero]
  apply Finset.sum_congr rfl
  intro g _
  rw [hRinv]
  exact (typeI_frame_window_eq_gram W w Y (g * R)).symm

/-! ## Subset-restricted automorphic bound for Class Type I -/

theorem class_typeI_normalized_test_family {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    let F (j : Bool) (p : UnskewCoordinates) :=
      if j then classTypeINormalizedBump r w p.2 else classTypeINormalizedLogBump r w p.2
    (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, Function.support (F j) ⊆ unskewedWindowStrip) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ normalizedWindowRectangle →
      ‖F j p‖ ≤ C ∧ ‖(unskewedAngular^[32]) (F j) p‖ ≤ C ∧ ‖(unskewedLaplacian^[16]) (F j) p‖ ≤ C := by
  intro F
  obtain ⟨h₁, h₂, hS₁, hS₂⟩ := typeI_normalized_gram_weights_smooth hr hr₂ w hw
  have hC (j : Bool) : ContDiff ℝ ∞ (F j) := by
    cases j
    · exact h₂.comp contDiff_snd
    · exact h₁.comp contDiff_snd
  have hS (j : Bool) : Function.support (F j) ⊆ unskewedWindowStrip := by
    intro p hp
    have h : p.2 ∈ Icc (1 / 2 : ℝ) 2 ×ˢ Icc (1 / 2 : ℝ) 1 := by
      cases j
      · exact hS₂ hp
      · exact hS₁ hp
    exact ⟨mem_univ _, ⟨(by norm_num : (1 : ℝ) / 5 ≤ 1 / 2).trans h.1.1, h.1.2.trans (by norm_num)⟩,
      ⟨(by norm_num : (1 : ℝ) / 5 ≤ 1 / 2).trans h.2.1, h.2.2.trans (by norm_num)⟩⟩
  choose B hB hBound using fun j (n m : ℕ) => bounded_unskewed_weight_derivatives (hC j) n m
  let L (j : Bool) := B j 0 0 + B j 0 32 + B j 16 0
  have hL (j : Bool) : 0 ≤ L j := add_nonneg (add_nonneg (hB j 0 0) (hB j 0 32)) (hB j 16 0)
  refine ⟨hC, hS, L true + L false, add_nonneg (hL true) (hL false), fun j p hp => ?_⟩
  have hT : L j ≤ L true + L false := by cases j <;> linarith only [hL true, hL false]
  have h₀ := hBound j 0 0 p hp
  have h₁' := hBound j 0 32 p hp
  have h₂' := hBound j 16 0 p hp
  simp only [Function.iterate_zero_apply] at h₀ h₁' h₂'
  exact ⟨(show ‖F j p‖ ≤ L j by dsimp only [L]; linarith only [h₀, hB j 0 32, hB j 16 0]).trans hT,
    (show ‖(unskewedAngular^[32]) (F j) p‖ ≤ L j by dsimp only [L]; linarith only [h₁', hB j 0 0, hB j 16 0]).trans hT,
    (show ‖(unskewedLaplacian^[16]) (F j) p‖ ≤ L j by dsimp only [L]; linarith only [h₂', hB j 0 0, hB j 0 32]).trans hT⟩

set_option maxHeartbeats 2600000 in
theorem class_typeI_finite_centered_kernel_from_reference {r η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hη : 0 < η) (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q₀ r₀ d : ℕ} (hq₀ : 0 < q₀) (hd : 0 < d) {Y P Z₀ Z₁ Z₂ : ℝ},
      ∀ (hY : 1 ≤ Y) (hP : 1 ≤ P), 1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → Y ≤ Z₀ * Z₁ * Z₂ →
      let q := q₀ * d
      let P' := (q₀ : ℝ) * P
      let D := classDiagFrame (Y / P') (div_pos (zero_lt_one.trans_le hY)
        (mul_pos (by exact_mod_cast hq₀) (zero_lt_one.trans_le hP)))
      let W := classTypeIFrameWindow (classTypeILogWeight r P q₀) w Y
      let E₁ := finitePointReferenceEnergy q Z₁ ({()} : Finset Unit) (fun _ => D) (fun _ => 1)
      let E₂ := finitePointReferenceEnergy q Z₂ (quadraticRoots q)
        (fun p => realHeegnerMatrix (classRootTrans p)) (fun _ => 1)
      ‖∑ p ∈ branchRoots q₀ r₀ d, centeredFrameTestKernel q (fun g => W (D * g))
        (D, realHeegnerMatrix (classRootTrans p))‖ ≤
        (C * (1 + Real.log P) * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η) *
          (Real.sqrt E₁ * Real.sqrt E₂) := by
  let F (j : Bool) (p : UnskewCoordinates) :=
    if j then classTypeINormalizedBump r w p.2 else classTypeINormalizedLogBump r w p.2
  obtain ⟨hF, hS, B, hB, hNorm⟩ := class_typeI_normalized_test_family hr hr₂ w hw
  obtain ⟨C, hC, hMain⟩ := uniform_finite_automorphic_normalized_test F hF hS hB hη
    (fun j p hp => (hNorm j p hp).1) (fun j p hp => (hNorm j p hp).2.1) (fun j p hp => (hNorm j p hp).2.2)
  refine ⟨C, hC, ?_⟩
  intro q₀ r₀ d hq₀ hd Y P Z₀ Z₁ Z₂ hY hP hZ₀ hZ₁ hZ₂ hZ q P' D W E₁ E₂
  haveI : NeZero q := ⟨(Nat.mul_pos hq₀ hd).ne'⟩
  let I : Finset Unit := {()}
  let J := branchRoots q₀ r₀ d
  let x (_ : Unit) := D
  let y (p : Fin q) := realHeegnerMatrix (classRootTrans p)
  let U := unskewedFrameTest Y (F true)
  let V := unskewedFrameTest Y (F false)
  have hU := unskewed_frame_test_compact_properties hY (hF true) (hS true)
  have hV := unskewed_frame_test_compact_properties hY (hF false) (hS false)
  have he : (fun g => W (D * g)) = fun g => (Real.log P : ℂ) * U g + V g :=
    funext fun g => class_typeI_frame_window_after_unskew (zero_lt_one.trans_le hP)
      (zero_lt_one.trans_le hY) hq₀ r w g
  have hS' (j : Bool) := hMain q j hY hZ₀ hZ₁ hZ₂ hZ I J x y (fun _ => 1) (fun _ => 1)
  have hJsub : J ⊆ quadraticRoots q := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, (mem_branchRoots.mp hp).1⟩
  have hE₂_le : finitePointReferenceEnergy q Z₂ J y (fun _ => 1) ≤ E₂ :=
    finitePointReferenceEnergy_subset_le q hZ₂ hJsub y (fun _ => 1)
  have hsqrt_le : Real.sqrt (finitePointReferenceEnergy q Z₂ J y (fun _ => 1)) ≤ Real.sqrt E₂ :=
    Real.sqrt_le_sqrt hE₂_le
  let K := C * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η *
    (Real.sqrt E₁ * Real.sqrt E₂)
  have hK_step (j : Bool) :
      ‖∑ p ∈ J, centeredFrameTestKernel q (unskewedFrameTest Y (F j)) (D, y p)‖ ≤ K := by
    have h1 : ‖∑ p ∈ J, centeredFrameTestKernel q (unskewedFrameTest Y (F j)) (D, y p)‖ ≤
        (C * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η) *
          (Real.sqrt E₁ * Real.sqrt (finitePointReferenceEnergy q Z₂ J y (fun _ => 1))) := by
      simpa only [finiteKernelPair, I, Finset.sum_singleton, x, map_one, one_mul] using hS' j
    refine h1.trans ?_
    have hcoef_nn : 0 ≤ C * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η := by
      have := Real.log_nonneg hY; positivity
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)) hcoef_nn
  have hB₁ : ‖∑ p ∈ J, centeredFrameTestKernel q U (D, y p)‖ ≤ K := hK_step true
  have hB₂ : ‖∑ p ∈ J, centeredFrameTestKernel q V (D, y p)‖ ≤ K := hK_step false
  have hSum : (∑ p ∈ J, centeredFrameTestKernel q (fun g => W (D * g)) (D, y p)) =
      (Real.log P : ℂ) * (∑ p ∈ J, centeredFrameTestKernel q U (D, y p)) +
        ∑ p ∈ J, centeredFrameTestKernel q V (D, y p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [he]
    exact class_centered_frame_test_lc q (Real.log P : ℂ) hU.1 hU.2 hV.1 hV.2 (D, y p)
  change ‖∑ p ∈ J, centeredFrameTestKernel q (fun g => W (D * g)) (D, y p)‖ ≤ _
  rw [hSum]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hP)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hB₁ (Real.log_nonneg hP)) hB₂).trans_eq ?_
  dsimp only [K]
  ring

/-! ## Class Type I base point kernel, fixed-g discrepancy, and Möbius assembly -/

def classTypeIBaseKernel (q₀ r₀ : ℕ) (Q : Finset ℕ) (W m : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) (Y : ℝ) (d : ℕ) : ℂ :=
  (∑ k ∈ Q.filter (fun k => d ∣ k), W k * classSmoothedCount q₀ r₀ w Y k) - (Y : ℂ) * m d

def classTypeIHaarMass (q₀ r₀ : ℕ) (r P : ℝ) (w : 𝓢(ℝ, ℂ)) (d : ℕ) : ℂ :=
  let W := classTypeILogWeight r P q₀
  let V := (realSL2FrameHaar (gamma0FrameDomain (q₀ * d))).toReal
  ((branchRoots q₀ r₀ d).card : ℂ) / (4 * (V : ℂ)) *
    ((∫ t : ℝ, w t) * ∫ y : ℝ in Set.Ioi 0, (((y⁻¹ : ℝ) : ℂ) * W (y⁻¹)))

theorem class_typeI_log_window_properties {r P Y : ℝ} {q₀ : ℕ}
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hP : 1 ≤ P) (hY : 0 < Y) (hq₀ : 2 ≤ q₀)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    Integrable (classTypeIHalfPlaneWindow (classTypeILogWeight r P q₀) w Y) ∧
    (∀ k : ℕ, 0 < k → k ∉ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ → classTypeILogWeight r P q₀ (((q₀ * k : ℕ) : ℝ)) = 0) ∧
    (∀ n : ℤ, n ∉ Finset.Icc 0 ⌊2 * Y⌋ → w ((n : ℝ) / Y) = 0) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hq0pos : 0 < q₀ := by omega
  have hqR : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqRpos : (0 : ℝ) < (q₀ : ℝ) := by linarith
  have hP' : 0 < (q₀ : ℝ) * P := mul_pos hqRpos hP0
  have hP'2 : (2 : ℝ) ≤ (q₀ : ℝ) * P := by nlinarith
  obtain ⟨hI_log, _, hS_int⟩ := typeI_log_window_properties hr hr₂ hP' hY w hw
  have hW_split (t : ℝ) (ht : 0 < t) :
      classTypeILogWeight r P q₀ t =
        (smoothModulusWeight r (t / ((q₀ : ℝ) * P)) : ℂ) * (Real.log t : ℂ) -
          (Real.log (q₀ : ℝ) : ℂ) * (smoothModulusWeight r (t / ((q₀ : ℝ) * P)) : ℂ) := by
    unfold classTypeILogWeight
    rw [Real.log_div ht.ne' hqRpos.ne', Complex.ofReal_sub]
    ring
  have hI_pure : Integrable (fun z : UpperHalfPlane =>
      (smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) : ℂ) * w ((z.re / z.im) / Y)) := by
    have hcont : Continuous (fun z : UpperHalfPlane =>
        (smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) : ℂ) * w ((z.re / z.im) / Y)) := by
      have hψ := Complex.continuous_ofReal.comp (smoothModulusWeight_properties hr).1.continuous
      have him : Continuous (fun z : UpperHalfPlane => z.im) := UpperHalfPlane.continuous_im
      have hre : Continuous (fun z : UpperHalfPlane => z.re) := UpperHalfPlane.continuous_re
      exact (hψ.comp ((him.inv₀ fun z => z.im_pos.ne').div_const _)).mul
        (w.continuous.comp ((hre.div him fun z => z.im_pos.ne').div_const Y))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (hI_log.norm.const_mul (Real.log 2)⁻¹).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hψ0 : smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) = 0
    · simp only [hψ0, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hlog2.le) (norm_nonneg _)
    · have hIoo : z.im⁻¹ / ((q₀ : ℝ) * P) ∈ Ioo (1 : ℝ) (r ^ 2) := by
        by_contra h
        exact hψ0 ((smoothModulusWeight_properties hr).2.2 _ h)
      have h2_le : (2 : ℝ) ≤ z.im⁻¹ := by
        have h1 : (q₀ : ℝ) * P < z.im⁻¹ := (one_lt_div hP').mp hIoo.1
        linarith
      have hlog_ge : Real.log 2 ≤ Real.log z.im⁻¹ := Real.log_le_log (by norm_num) h2_le
      have hlog_pos : 0 < Real.log z.im⁻¹ := hlog2.trans_le hlog_ge
      change ‖(smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) : ℂ) * w ((z.re / z.im) / Y)‖ ≤
        (Real.log 2)⁻¹ * ‖((smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) : ℂ) * (Real.log z.im⁻¹ : ℂ)) *
          w ((z.re / z.im) / Y)‖
      simp only [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
      have hle : 1 ≤ (Real.log 2)⁻¹ * Real.log z.im⁻¹ := by
        rw [inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
      have hnn : 0 ≤ ‖smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P))‖ * ‖w ((z.re / z.im) / Y)‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc ‖smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P))‖ * ‖w ((z.re / z.im) / Y)‖
          = 1 * (‖smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P))‖ * ‖w ((z.re / z.im) / Y)‖) := (one_mul _).symm
        _ ≤ ((Real.log 2)⁻¹ * Real.log z.im⁻¹) *
              (‖smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P))‖ * ‖w ((z.re / z.im) / Y)‖) :=
            mul_le_mul_of_nonneg_right hle hnn
        _ = (Real.log 2)⁻¹ * (‖smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P))‖ *
              (Real.log z.im⁻¹ * ‖w ((z.re / z.im) / Y)‖)) := by ring
  refine ⟨?_, ?_, hS_int⟩
  · have hEq : classTypeIHalfPlaneWindow (classTypeILogWeight r P q₀) w Y =
        fun z : UpperHalfPlane =>
          ((smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) : ℂ) * (Real.log z.im⁻¹ : ℂ)) * w ((z.re / z.im) / Y) -
          (Real.log (q₀ : ℝ) : ℂ) * ((smoothModulusWeight r (z.im⁻¹ / ((q₀ : ℝ) * P)) : ℂ) * w ((z.re / z.im) / Y)) := by
      funext z
      unfold classTypeIHalfPlaneWindow
      rw [hW_split z.im⁻¹ (inv_pos.mpr z.im_pos)]
      ring
    rw [hEq]
    exact hI_log.sub (hI_pure.const_mul _)
  · intro k hk hnot
    rw [classTypeILogWeight_apply_mul r P hq0pos k]
    unfold fsixWindowWeight
    have hnotIoo : ((k : ℝ) / P) ∉ Ioo (1 : ℝ) (r ^ 2) := by
      rintro ⟨h1, h2⟩
      apply hnot
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · have hP_lt_k : P < (k : ℝ) := (one_lt_div hP0).mp h1
        exact (Nat.floor_lt hP0.le).mpr hP_lt_k
      · have hk_lt : (k : ℝ) < 2 * P := by
          have := (div_lt_iff₀ hP0).mp h2
          nlinarith
        exact Nat.le_floor hk_lt.le
    rw [(smoothModulusWeight_properties hr).2.2 _ hnotIoo, zero_mul, Complex.ofReal_zero]

theorem class_typeI_kernel_identification {q₀ r₀ d : ℕ} (hq₀ : 2 ≤ q₀) (hd : 0 < d) (hr₀ : r₀ < q₀)
    {r P Y : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hP : 1 ≤ P) (hY : 0 < Y)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    let q := q₀ * d
    let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
    let P' := (q₀ : ℝ) * P
    let D := classDiagFrame (Y / P') (div_pos hY (mul_pos (by exact_mod_cast (show 0 < q₀ by omega)) (zero_lt_one.trans_le hP)))
    let W := classTypeIFrameWindow (classTypeILogWeight r P q₀) w Y
    (4 : ℂ) * classTypeIBaseKernel q₀ r₀ Q (typeISieveModulusWeight r P)
        (classTypeIHaarMass q₀ r₀ r P w) w Y d =
      ∑ p ∈ branchRoots q₀ r₀ d, centeredFrameTestKernel q (fun g => W (D * g))
        (D, realHeegnerMatrix (classRootTrans p)) := by
  intro q Q P' D W
  have hq0pos : 0 < q₀ := by omega
  haveI : NeZero q := ⟨(Nat.mul_pos hq0pos hd).ne'⟩
  let T_k := Q.filter (fun k => d ∣ k)
  let V : ℝ := (realSL2FrameHaar (gamma0FrameDomain q)).toReal
  have hV : 0 < V := class_gamma0_frame_covolume_pos q
  obtain ⟨hI, hQout, hS⟩ := class_typeI_log_window_properties hr hr₂ hP hY hq₀ w hw
  have hTk : ∀ k ∈ T_k, 0 < k ∧ d ∣ k := fun k hk =>
    ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩
  have hWout : ∀ k : ℕ, 0 < k → d ∣ k → k ∉ T_k → classTypeILogWeight r P q₀ (((q₀ * k : ℕ) : ℝ)) = 0 :=
    fun k hk hdk hnot => hQout k hk (fun h => hnot (Finset.mem_filter.mpr ⟨h, hdk⟩))
  have hRaw := class_typeI_single_window_automorphic_sum hq0pos hd hr₀ T_k hTk
    (Finset.Icc 0 ⌊2 * Y⌋) (classTypeILogWeight r P q₀) w hY hS hWout
  have hWt : (∑ k ∈ T_k, classTypeILogWeight r P q₀ (((q₀ * k : ℕ) : ℝ)) * classSmoothedCount q₀ r₀ w Y k) =
      ∑ k ∈ T_k, typeISieveModulusWeight r P k * classSmoothedCount q₀ r₀ w Y k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [classTypeILogWeight_apply_mul r P hq0pos k]
    rfl
  rw [hWt] at hRaw
  have hHaar : (∫ g : RealSL2, W g ∂realSL2FrameHaar) =
      (Y : ℂ) * ((∫ t : ℝ, w t) * ∫ y : ℝ in Set.Ioi 0, (((y⁻¹ : ℝ) : ℂ) * classTypeILogWeight r P q₀ (y⁻¹))) :=
    (typeI_frame_window_haar_scales (classTypeILogWeight r P q₀) w hY hI).trans (mul_assoc _ _ _)
  have hPer (p : Fin q) :
      centeredFrameTestKernel q (fun g => W (D * g)) (D, realHeegnerMatrix (classRootTrans p)) =
        (∑' γ : CongruenceSubgroup.Gamma0 q, W (realHeegnerMatrix (γ.val * classRootTrans p))) -
          (∫ g : RealSL2, W g ∂realSL2FrameHaar) / (V : ℂ) := by
    unfold centeredFrameTestKernel centeredAutomorphicKernel
    dsimp only
    have hIntShift : (∫ g : RealSL2, W (D * g) ∂realSL2FrameHaar) = ∫ g : RealSL2, W g ∂realSL2FrameHaar :=
      (measurePreserving_mul_left realSL2FrameHaar D).integral_comp (MeasurableEquiv.mulLeft D).measurableEmbedding W
    apply congrArg₂ Sub.sub
    · apply tsum_congr
      intro γ
      simp only [mul_assoc, mul_inv_cancel_left]
      exact congrArg W (map_mul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ.val (classRootTrans p)).symm
    · exact congrArg (· / (V : ℂ)) hIntShift
  simp_rw [hPer]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hRaw, hHaar]
  unfold classTypeIBaseKernel classTypeIHaarMass
  change (4 : ℂ) * ((∑ k ∈ T_k, typeISieveModulusWeight r P k * classSmoothedCount q₀ r₀ w Y k) - _) = _
  dsimp only [V, q] at hV ⊢
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']

/-! ## Uniform Type I power saving for fixed divisor g ∣ d₀ and full Möbius assembly -/

def classTypeIRefScale (x P : ℝ) (q₀ : ℕ) (ν : ℝ) : ℝ :=
  2 * ((q₀ : ℝ) * P) * x ^ (ν / 16)

theorem class_typeI_moebius_coprime_identity {q₀ r₀ d₀ d : ℕ} (hq₀ : q₀ = 2 * d₀ ^ 2)
    (hd₀_odd : Odd d₀) (hd₀_pos : 0 < d₀) (hr₀ : r₀ < q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1)
    (hd_cop : d.Coprime q₀) (Q : Finset ℕ) (hQpos : ∀ k ∈ Q, 0 < k)
    (W : ℕ → ℝ) (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0) {X : ℝ} (hX : 0 < X) :
    (∑ k ∈ Q.filter (fun k => d ∣ k), W k * hybridClassError q₀ r₀ w X k) =
      ∑ g ∈ d₀.divisors, (ArithmeticFunction.moebius g : ℝ) *
        (∑ k ∈ Q.filter (fun k => g * d ∣ k), W k * (classSmoothedDiscrepancy q₀ r₀ w X k).re) := by
  have hq0pos : 0 < q₀ := by rw [hq₀]; positivity
  have hswap :
      (∑ g ∈ d₀.divisors, (ArithmeticFunction.moebius g : ℝ) *
        (∑ k ∈ Q.filter (fun k => g * d ∣ k), W k * (classSmoothedDiscrepancy q₀ r₀ w X k).re)) =
      ∑ k ∈ Q.filter (fun k => d ∣ k),
        W k * (classSmoothedDiscrepancy q₀ r₀ w X k).re *
          (∑ g ∈ (Nat.gcd d₀ k).divisors, (ArithmeticFunction.moebius g : ℝ)) := by
    have hinner (g : ℕ) (hg : g ∈ d₀.divisors) :
        (ArithmeticFunction.moebius g : ℝ) *
          (∑ k ∈ Q.filter (fun k => g * d ∣ k), W k * (classSmoothedDiscrepancy q₀ r₀ w X k).re) =
        ∑ k ∈ Q.filter (fun k => d ∣ k),
          if g ∣ k then (ArithmeticFunction.moebius g : ℝ) * (W k * (classSmoothedDiscrepancy q₀ r₀ w X k).re) else 0 := by
      have hgd_dvd : g ∣ d₀ := Nat.dvd_of_mem_divisors hg
      have hgd_cop : g.Coprime d := by
        have hq_g : g ∣ q₀ := by rw [hq₀]; exact dvd_mul_of_dvd_right (dvd_pow hgd_dvd (by norm_num)) 2
        exact hd_cop.symm.coprime_dvd_left hq_g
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
    intro k hk
    have hsub : d₀.divisors.filter (fun g => g ∣ k) = (Nat.gcd d₀ k).divisors := by
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hgcdnz : Nat.gcd d₀ k ≠ 0 := by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega
      have hd0ne : d₀ ≠ 0 := hd₀_pos.ne'
      tauto
    rw [← Finset.sum_filter, hsub, ← Finset.sum_mul, mul_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : 0 < k := hQpos k (Finset.mem_filter.mp hk).1
  have hmoeb : (∑ g ∈ (Nat.gcd d₀ k).divisors, (ArithmeticFunction.moebius g : ℝ)) =
      if Nat.gcd d₀ k = 1 then 1 else 0 := by
    have hZ : (∑ g ∈ (Nat.gcd d₀ k).divisors, (ArithmeticFunction.moebius g : ℤ)) =
        if Nat.gcd d₀ k = 1 then 1 else 0 := by
      have hm0 : Nat.gcd d₀ k ≠ 0 := fun h0 => by have := (Nat.gcd_eq_zero_iff.mp h0).1; omega
      have hv := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd d₀ k)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (f := fun a b =>
          ArithmeticFunction.moebius a * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)] at hv
      have hterm : (∑ g ∈ (Nat.gcd d₀ k).divisors,
            ArithmeticFunction.moebius g *
              (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (Nat.gcd d₀ k / g)) =
          ∑ g ∈ (Nat.gcd d₀ k).divisors, (ArithmeticFunction.moebius g : ℤ) := by
        apply Finset.sum_congr rfl
        intro g hg
        have hq_ne : Nat.gcd d₀ k / g ≠ 0 := by
          have hg_le : g ≤ Nat.gcd d₀ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hg)
          exact (Nat.div_pos hg_le (Nat.pos_of_mem_divisors hg)).ne'
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq_ne]
      rwa [hterm] at hv
    have hR : ((∑ g ∈ (Nat.gcd d₀ k).divisors, (ArithmeticFunction.moebius g : ℤ) : ℤ) : ℝ) =
        ((if Nat.gcd d₀ k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
    push_cast at hR
    split_ifs at hR ⊢ <;> simpa using hR
  rw [hmoeb]
  by_cases h2k : 2 ∣ k
  · have h4 : 4 ∣ q₀ * k := by
      rw [hq₀]
      obtain ⟨t, ht⟩ := h2k
      refine ⟨d₀ ^ 2 * t, ?_⟩
      rw [ht]; ring
    have hsc0 : classSmoothedCount q₀ r₀ w X k = 0 := by
      unfold classSmoothedCount
      have hz (n : ℤ) : (if (q₀ : ℤ) ∣ n - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / X) else 0) = 0 := by
        have hndvd : ¬ ((q₀ * k : ℕ) : ℤ) ∣ n ^ 2 + 1 := by
          intro hd
          have h4n : (4 : ℤ) ∣ n ^ 2 + 1 :=
            (by exact_mod_cast h4 : (4 : ℤ) ∣ ((q₀ * k : ℕ) : ℤ)).trans hd
          obtain ⟨m, hm⟩ := h4n
          have hmod : (n ^ 2 + 1) % 4 = 0 := Int.emod_eq_zero_of_dvd ⟨m, hm⟩
          have hcase : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
          have hstep : (n ^ 2 + 1) % 4 = ((n % 4) ^ 2 + 1) % 4 := by
            simp [Int.add_emod, Int.mul_emod, pow_two]
          rw [hmod] at hstep
          rcases hcase with h | h | h | h <;> rw [h] at hstep <;> norm_num at hstep
        exact if_neg fun hc => hndvd hc.2
      exact (tsum_congr hz).trans tsum_zero
    have hbr0 : (branchRoots q₀ r₀ k).card = 0 := by
      rw [branchRoots_eq_empty_of_four_dvd h4, Finset.card_empty]
    have hdisc0 : classSmoothedDiscrepancy q₀ r₀ w X k = 0 := by
      unfold classSmoothedDiscrepancy
      rw [hsc0, hbr0]; simp
    have hncop : ¬ k.Coprime q₀ := by
      intro hc
      have h2q : 2 ∣ q₀ := by rw [hq₀]; exact dvd_mul_right 2 _
      have := Nat.dvd_gcd h2k h2q
      rw [hc.gcd_eq_one] at this
      omega
    rw [hybridClassError_eq_zero_of_not_coprime w X hncop, hdisc0, Complex.zero_re]
    ring
  · by_cases hgcd : Nat.gcd d₀ k = 1
    · have hcop_d0 : k.Coprime d₀ := (Nat.gcd_comm k d₀).trans hgcd
      have hcop_2 : k.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2k).symm
      have hcop : k.Coprime q₀ := by
        rw [hq₀]
        exact hcop_2.mul_right (hcop_d0.pow_right 2)
      rw [ite_eq_left hgcd, mul_one,
          hybridClassError_eq_discrepancy_re_of_coprime hq0pos hkpos hr₀ hroot hcop w hw X]
    · have hncop : ¬ k.Coprime q₀ := by
        intro hc
        have hd0_dvd : d₀ ∣ q₀ := by rw [hq₀]; exact dvd_mul_of_dvd_right (dvd_pow_self d₀ (by norm_num)) 2
        have hcop_d0 : k.Coprime d₀ := hc.coprime_dvd_right hd0_dvd
        exact hgcd ((Nat.gcd_comm d₀ k).trans hcop_d0.gcd_eq_one)
      rw [ite_eq_right hgcd, mul_zero, hybridClassError_eq_zero_of_not_coprime w X hncop, mul_zero]

theorem class_typeI_poisson_tail_bound {r ν x P : ℝ} {q₀ r₀ g D A_pois : ℕ}
    (hr : 1 < r) (hν : 0 < ν) (hx10 : 10 ≤ x)
    (hq0_pos : 0 < q₀) (hr₀_lt : r₀ < q₀) (hP0 : 0 < P)
    (w : 𝓢(ℝ, ℂ)) (hA_pois' : 12 ≤ (ν / 16) * ((A_pois + 1 : ℕ) : ℝ))
    (hD_le : (D : ℝ) ≤ x ^ (1 / 2 - ν))
    (hP'2 : (q₀ : ℝ) * P ≤ x ^ (2 : ℕ))
    (hYref_ge_x : x ≤ classTypeIRefScale x P q₀ ν) :
    let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
    let Yref := classTypeIRefScale x P q₀ ν
    let B_pois := shortPoissonConstant w A_pois
    (∑ d ∈ Finset.Ioc 0 D, (x / Yref) * ∑ k ∈ Q.filter (fun k => g * d ∣ k),
      |fsixWindowWeight r P k| * ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖) ≤
    32 * B_pois * x ^ (1 - ν / 4) := by
  intro Q Yref B_pois
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hB_pois : 0 ≤ B_pois := shortPoissonConstant_nonneg w A_pois
  have hYref_pos : 0 < Yref := hx0.trans_le hYref_ge_x
  let P' := (q₀ : ℝ) * P
  have hP'0 : 0 < P' := mul_pos (by exact_mod_cast hq0_pos) hP0
  have hterm_k (k : ℕ) (hk : k ∈ Q) :
      |fsixWindowWeight r P k| * ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖ ≤
        8 * B_pois * x ^ (-6 : ℝ) := by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    have hkpos : 0 < k := Nat.zero_lt_of_lt hk1
    have hk_le : (k : ℝ) ≤ 2 * P := (Nat.le_floor_iff (by positivity : 0 ≤ 2 * P)).mp hk2
    have hqk_le : ((q₀ * k : ℕ) : ℝ) ≤ 2 * P' := by
      push_cast; dsimp [P']; nlinarith
    have hW_le : |fsixWindowWeight r P k| ≤ 2 * x ^ (2 : ℕ) := by
      have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hL := Real.log_nonneg hkR1
      have hψ := (smoothModulusWeight_properties hr).2.1 ((k : ℝ) / P)
      rw [fsixWindowWeight, abs_of_nonneg (mul_nonneg hψ.1 hL)]
      calc smoothModulusWeight r ((k : ℝ) / P) * Real.log (k : ℝ)
          ≤ 1 * Real.log (k : ℝ) := mul_le_mul_of_nonneg_right hψ.2 hL
        _ ≤ (k : ℝ) := by rw [one_mul]; exact Real.log_le_self (by positivity)
        _ ≤ 2 * P := hk_le
        _ ≤ 2 * P' := by dsimp [P']; nlinarith [show (1 : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast hq0_pos]
        _ ≤ 2 * x ^ (2 : ℕ) := by gcongr
    have hbr_le : ((branchRoots q₀ r₀ k).card : ℝ) ≤ 2 * x ^ (2 : ℕ) := by
      have h1 : (branchRoots q₀ r₀ k).card ≤ q₀ * k := by
        have := Finset.card_le_univ (branchRoots q₀ r₀ k)
        simpa [Fintype.card_fin] using this
      calc ((branchRoots q₀ r₀ k).card : ℝ) ≤ ((q₀ * k : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ 2 * P' := hqk_le
        _ ≤ 2 * x ^ (2 : ℕ) := by gcongr
    have hdisc := classSmoothedDiscrepancy_short_le hq0_pos hkpos hr₀_lt w A_pois hYref_pos
    have hrat : ((q₀ * k : ℕ) : ℝ) / Yref ≤ x ^ (-(ν / 16)) := by
      calc ((q₀ * k : ℕ) : ℝ) / Yref ≤ (2 * P') / Yref := div_le_div_of_nonneg_right hqk_le hYref_pos.le
        _ = x ^ (-(ν / 16)) := by
            dsimp [Yref, classTypeIRefScale, P']
            rw [Real.rpow_neg hx0.le]; field_simp [hP'0.ne', (Real.rpow_pos_of_pos hx0 (ν / 16)).ne']
    have hpow_le : (((q₀ * k : ℕ) : ℝ) / Yref) ^ (A_pois + 1) ≤ x ^ (-12 : ℝ) := by
      calc _ ≤ (x ^ (-(ν / 16))) ^ (A_pois + 1) := pow_le_pow_left₀ (by positivity) hrat _
        _ = x ^ (-((ν / 16) * ((A_pois + 1 : ℕ) : ℝ))) := by
            rw [← Real.rpow_mul_natCast hx0.le]; congr 1; ring
        _ ≤ x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hA_pois'])
    have hdisc_le : ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖ ≤ 2 * B_pois * x ^ (-10 : ℝ) := by
      calc _ ≤ B_pois * (2 * x ^ (2 : ℕ)) * x ^ (-12 : ℝ) :=
            hdisc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbr_le hB_pois) hpow_le
              (by positivity) (by positivity))
        _ = 2 * B_pois * (x ^ ((2 : ℕ) : ℝ) * x ^ (-12 : ℝ)) := by rw [Real.rpow_natCast]; ring
        _ = 2 * B_pois * x ^ (-10 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    calc _ ≤ (2 * x ^ (2 : ℕ)) * (2 * B_pois * x ^ (-10 : ℝ)) :=
          mul_le_mul hW_le hdisc_le (norm_nonneg _) (by positivity)
      _ = 4 * B_pois * (x ^ ((2 : ℕ) : ℝ) * x ^ (-10 : ℝ)) := by rw [Real.rpow_natCast]; ring
      _ = 4 * B_pois * x ^ (-8 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ 8 * B_pois * x ^ (-6 : ℝ) := by
          have h1 : x ^ (-8 : ℝ) ≤ x ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          nlinarith [Real.rpow_pos_of_pos hx0 (-6 : ℝ)]
  have hQcard : (Q.card : ℝ) ≤ 2 * x ^ (2 : ℕ) := by
    have h1 : Q.card ≤ ⌊2 * P⌋₊ := by rw [Nat.card_Ioc]; omega
    calc (Q.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * P := Nat.floor_le (by positivity)
      _ ≤ 2 * P' := by dsimp [P']; nlinarith [show (1 : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast hq0_pos]
      _ ≤ 2 * x ^ (2 : ℕ) := by gcongr
  have hxY1 : x / Yref ≤ 1 := (div_le_one hYref_pos).mpr hYref_ge_x
  calc _ ≤ ∑ _d ∈ Finset.Ioc 0 D, 1 * ((Q.card : ℝ) * (8 * B_pois * x ^ (-6 : ℝ))) := by
        apply Finset.sum_le_sum
        intro d _
        apply mul_le_mul hxY1 _ (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
        calc _ ≤ ∑ k ∈ Q, |fsixWindowWeight r P k| * ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                mul_nonneg (abs_nonneg _) (norm_nonneg _)
          _ ≤ ∑ _k ∈ Q, (8 * B_pois * x ^ (-6 : ℝ)) := Finset.sum_le_sum hterm_k
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (D : ℝ) * ((Q.card : ℝ) * (8 * B_pois * x ^ (-6 : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, one_mul]
    _ ≤ x ^ (1 / 2 - ν) * ((2 * x ^ (2 : ℕ)) * (8 * B_pois * x ^ (-6 : ℝ))) := by
        gcongr
    _ = 16 * B_pois * (x ^ (1 / 2 - ν) * x ^ ((2 : ℕ) : ℝ) * x ^ (-6 : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = 16 * B_pois * x ^ (-(7 / 2) - ν) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 2; push_cast; ring
    _ ≤ 32 * B_pois * x ^ (1 - ν / 4) := by
        have h1 : x ^ (-(7 / 2) - ν) ≤ x ^ (1 - ν / 4) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
        nlinarith [Real.rpow_pos_of_pos hx0 (1 - ν / 4)]

set_option maxHeartbeats 4000000 in
theorem class_uniform_typeI_power {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (w : 𝓢(ℝ, ℂ)) (hwr : ∀ t, (w t).im = 0)
    (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop, ∀ d₀ r₀_in : ℕ, 1 ≤ d₀ → (d₀ : ℝ) ≤ Real.log (2 + x) →
      r₀_in < d₀ ^ 2 → d₀ ^ 2 ∣ r₀_in ^ 2 + 1 →
      ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
        let q₀ := classMod d₀
        let r₀ := classRoot d₀ r₀_in
        let D := ⌊x ^ (1 / 2 - ν)⌋₊
        ∑ d ∈ Finset.Ioc 0 D,
          |∑ k ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun k => d ∣ k),
            fsixWindowWeight r P k * ((q₀ : ℝ) * hybridClassError q₀ r₀ w x k)| ≤
          x ^ (1 - ν / 16) := by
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
  have hlog_small : ∀ᶠ x : ℝ in atTop,
      2 * (Real.log (2 + x)) ^ 3 ≤ x ^ (ν / 32) ∧
      (Real.log x) ^ 5 ≤ x ^ (ν / 32) ∧
      (40 : ℝ) * (2 * (Real.log (2 + x)) ^ 3) * x ^ (1 / 2 - ν) ≤ x ∧
      (2 * (Real.log (2 + x)) ^ 3 * x ^ (1 / 2 - ν)) ^ 2 ≤ x ∧
      (1 : ℝ) ≤ x / (Real.log x) ^ 5 ∧
      (2 : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      (2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ) ≤ x ^ (2 : ℕ) ∧
      2 * (2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) ∧
      (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois + 1) * x ^ (-(ν / 8)) ≤ 1 := by
    have hlog2t_pow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
        Tendsto (fun x : ℝ => (Real.log (2 + x)) ^ k / x ^ δ) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ k / u ^ δ) atTop (nhds 0) := by
        simpa [Real.rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).tendsto_div_nhds_zero
      have hcomp := h1.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
      have hrat : Tendsto (fun x : ℝ => ((2 + x) / x) ^ δ) atTop (nhds ((1 : ℝ) ^ δ)) := by
        have hq : Tendsto (fun x : ℝ => (2 + x) / x) atTop (nhds 1) := by
          have h2 : Tendsto (fun x : ℝ => 2 / x + 1) atTop (nhds (0 + 1)) :=
            (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
          rw [zero_add] at h2
          refine h2.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
        exact ((Real.continuousAt_rpow_const (1 : ℝ) δ (Or.inl one_ne_zero)).tendsto.comp hq)
      rw [Real.one_rpow] at hrat
      have hmul := hcomp.mul hrat
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply, id_eq]
      rw [Real.div_rpow (by linarith) hx.le]
      have h2x : (2 + x) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by linarith) δ).ne'
      field_simp [h2x]
    have hlogt_pow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
        Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ δ) atTop (nhds 0) := by
      simpa [Real.rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      (hlog2t_pow 3 (show 0 < ν / 32 by positivity)).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      (hlogt_pow 5 (show 0 < ν / 32 by positivity)).eventually_lt_const zero_lt_one,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).eventually_ge_atTop (80 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 8 by positivity)).eventually_ge_atTop
        (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois + 1)]
      with x hx10 h1 h2 h80 hKbig
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog2t_nn : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
    have hlog2t_le : 2 * (Real.log (2 + x)) ^ 3 ≤ x ^ (ν / 32) := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp h1
      linarith
    have hlogx4_le : (Real.log x) ^ 5 ≤ x ^ (ν / 32) :=
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp h2).le.trans (by ring_nf; exact le_rfl)
    have h2ge : (2 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by linarith
    have h40_le : (40 : ℝ) * (2 * (Real.log (2 + x)) ^ 3) * x ^ (1 / 2 - ν) ≤ x := by
      calc _ ≤ x ^ (1 / 8 : ℝ) * x ^ (ν / 32) * x ^ (1 / 2 - ν) := by
            have h40 : (40 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by linarith
            gcongr
        _ = x ^ (1 / 8 + ν / 32 + (1 / 2 - ν)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν, hν'])
        _ = x := Real.rpow_one x
    have hsq_le : (2 * (Real.log (2 + x)) ^ 3 * x ^ (1 / 2 - ν)) ^ 2 ≤ x := by
      have h1' : 2 * (Real.log (2 + x)) ^ 3 * x ^ (1 / 2 - ν) ≤ x ^ (1 / 2 - ν / 2) := by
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
      exact hlogx4_le.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (show ν / 32 ≤ 1 by linarith only [hν']))
    have h2log2_le : 2 * (Real.log (2 + x)) ^ 2 ≤ x ^ (ν / 32) := by
      have h2t1 : 1 ≤ Real.log (2 + x) := by
        have : Real.exp 1 ≤ 2 + x := by linarith [Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le (by linarith)).mpr this
      have : (Real.log (2 + x)) ^ 2 ≤ (Real.log (2 + x)) ^ 3 := by
        nlinarith [sq_nonneg (Real.log (2 + x))]
      linarith
    have hP2_le : (2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ) ≤ x ^ (2 : ℕ) := by
      calc _ ≤ x ^ (ν / 32) * x ^ (13231 / 10000 : ℝ) := by gcongr
        _ = x ^ (ν / 32 + 13231 / 10000) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
        _ = x ^ (2 : ℕ) := Real.rpow_natCast x 2
    have hY3_le : 2 * (2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) := by
      calc _ ≤ x ^ (1 / 8 : ℝ) * x ^ (ν / 32) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) := by gcongr
        _ = x ^ (1 / 8 + ν / 32 + 13231 / 10000 + ν / 16) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ x ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
        _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    have hK_step : (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois + 1) * x ^ (-(ν / 8)) ≤ 1 := by
      have h1' := mul_le_mul_of_nonneg_right hKbig (Real.rpow_nonneg hx0.le (-(ν / 8)))
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at h1'
      exact h1'
    exact ⟨hlog2t_le, hlogx4_le, h40_le, hsq_le, hdiv1, h2ge, hP2_le, hY3_le, hK_step⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ), hIdentity, hlog_small] with x hx10 hId hLog
  intro d₀ r₀_in hd₀ hd₀_log hr₀_in hroot P hP_lo hP_hi q₀ r₀ D
  obtain ⟨hlog2t_le, hlogx4_le, h40_le, hsq_le, hdiv1, h2ge, hP2_le, hY3_le, hK_step⟩ := hLog
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hq0_eq : q₀ = 2 * d₀ ^ 2 := rfl
  have hq0_ge2 : 2 ≤ q₀ := by dsimp [q₀, classMod]; nlinarith
  have hq0_pos : 0 < q₀ := by omega
  have hq0_Rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
  have hr₀_lt : r₀ < q₀ := classRoot_lt hr₀_in
  have hqroot : q₀ ∣ r₀ ^ 2 + 1 := classMod_dvd_classRoot_sq_add_one hroot
  have hd₀_odd : Odd d₀ := odd_of_sq_dvd_sq_add_one hroot
  have hP1 : (1 : ℝ) ≤ P := hdiv1.trans hP_lo
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1 (show 0 ≤ 1 / 2 - ν by linarith only [hν']))
  have hD_le : (D : ℝ) ≤ x ^ (1 / 2 - ν) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hD_lo : x ^ (1 / 2 - ν) / 2 ≤ (D : ℝ) := by
    have hTwo := h2ge.trans (Real.rpow_le_rpow_of_exponent_le hx1 (show 1 / 8 ≤ 1 / 2 - ν by linarith only [hν']))
    have hFl := Nat.lt_floor_add_one (x ^ (1 / 2 - ν))
    change x ^ (1 / 2 - ν) < (D : ℝ) + 1 at hFl
    linarith only [hTwo, hFl]
  have hq0_le : (q₀ : ℝ) ≤ 2 * (Real.log (2 + x)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d₀) hd₀_log 2
    have hcast : (q₀ : ℝ) = 2 * (d₀ : ℝ) ^ 2 := by dsimp [q₀, classMod]; push_cast; ring
    linarith
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let P' := (q₀ : ℝ) * P
  let Yref := classTypeIRefScale x P q₀ ν
  have hP'1 : (1 : ℝ) ≤ P' := by
    have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (show 1 ≤ q₀ by omega)
    nlinarith
  have hP'0 : 0 < P' := zero_lt_one.trans_le hP'1
  have hP'2 : P' ≤ x ^ (2 : ℕ) := by
    calc P' = (q₀ : ℝ) * P := rfl
      _ ≤ (2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ) := by gcongr
      _ ≤ x ^ (2 : ℕ) := hP2_le
  have hYref_ge_x : x ≤ Yref := by
    have h1 : x = (x / (Real.log x) ^ 5) * (Real.log x) ^ 5 := by
      field_simp [(pow_pos hlogx_pos 5).ne']
    have h2 : (Real.log x) ^ 5 ≤ 2 * (q₀ : ℝ) * x ^ (ν / 16) := by
      have hq2R : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0_ge2
      have hpow : x ^ (ν / 32) ≤ x ^ (ν / 16) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
      nlinarith [hlogx4_le, Real.rpow_pos_of_pos hx0 (ν / 16)]
    calc x = (x / (Real.log x) ^ 5) * (Real.log x) ^ 5 := h1
      _ ≤ P * (2 * (q₀ : ℝ) * x ^ (ν / 16)) := mul_le_mul hP_lo h2 (by positivity) hP0.le
      _ = Yref := by unfold Yref classTypeIRefScale; ring
  have hYref_le_x3 : Yref ≤ x ^ (3 : ℕ) := by
    calc Yref = 2 * ((q₀ : ℝ) * P) * x ^ (ν / 16) := rfl
      _ ≤ 2 * ((2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ)) * x ^ (ν / 16) := by gcongr
      _ = 2 * (2 * (Real.log (2 + x)) ^ 2) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) := by ring
      _ ≤ x ^ (3 : ℕ) := hY3_le
  have hdrop_d :
      (∑ d ∈ Finset.Ioc 0 D,
        |∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * ((q₀ : ℝ) * hybridClassError q₀ r₀ w x k)|) =
      (q₀ : ℝ) * ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime q₀),
        |∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * hybridClassError q₀ r₀ w x k| := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hcop : d.Coprime q₀
    · rw [ite_eq_left hcop]
      have hpull : (∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * ((q₀ : ℝ) * hybridClassError q₀ r₀ w x k)) =
          (q₀ : ℝ) * (∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * hybridClassError q₀ r₀ w x k) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hpull, abs_mul, abs_of_pos hq0_Rpos]
    · rw [ite_eq_right hcop]
      have hz : (∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * ((q₀ : ℝ) * hybridClassError q₀ r₀ w x k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hdk : d ∣ k := (Finset.mem_filter.mp hk).2
        have hncop : ¬ k.Coprime q₀ := fun hkc => hcop (hkc.coprime_dvd_left hdk)
        rw [hybridClassError_eq_zero_of_not_coprime w x hncop, mul_zero, mul_zero]
      rw [hz, abs_zero]
  rw [hdrop_d]
  have hmoeb_bound :
      (∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime q₀),
        |∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * hybridClassError q₀ r₀ w x k|) ≤
      ∑ g ∈ d₀.divisors, ∑ d ∈ Finset.Ioc 0 D,
        |∑ k ∈ Q.filter (fun k => g * d ∣ k),
          fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| := by
    have hQpos : ∀ k ∈ Q, 0 < k := fun k hk => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hk).1
    calc _ = ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime q₀),
              |∑ g ∈ d₀.divisors, (ArithmeticFunction.moebius g : ℝ) *
                (∑ k ∈ Q.filter (fun k => g * d ∣ k),
                  fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re)| := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [class_typeI_moebius_coprime_identity hq0_eq hd₀_odd (by omega) hr₀_lt hqroot
            (Finset.mem_filter.mp hd).2 Q hQpos (fsixWindowWeight r P) w hwr hx0]
      _ ≤ ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime q₀),
            ∑ g ∈ d₀.divisors,
              |∑ k ∈ Q.filter (fun k => g * d ∣ k),
                fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| := by
          apply Finset.sum_le_sum
          intro d _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
          rw [abs_mul]
          have hμ : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
            have h1 : |ArithmeticFunction.moebius g| ≤ 1 := by
              change |(if Squarefree g then (-1 : ℤ) ^ ArithmeticFunction.cardFactors g else 0)| ≤ 1
              split_ifs <;> simp
            exact_mod_cast h1
          exact mul_le_of_le_one_left (abs_nonneg _) hμ
      _ = ∑ g ∈ d₀.divisors, ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime q₀),
            |∑ k ∈ Q.filter (fun k => g * d ∣ k),
              fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| := Finset.sum_comm
      _ ≤ ∑ g ∈ d₀.divisors, ∑ d ∈ Finset.Ioc 0 D,
            |∑ k ∈ Q.filter (fun k => g * d ∣ k),
              fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| :=
          Finset.sum_le_sum fun g _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hfixed_g (g : ℕ) (hg : g ∈ d₀.divisors) :
      (∑ d ∈ Finset.Ioc 0 D,
        |∑ k ∈ Q.filter (fun k => g * d ∣ k),
          fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re|) ≤
      (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) *
        x ^ (1 - ν / 4) := by
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    have hg_le_d0 : g ≤ d₀ := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg)
    let D' := q₀ * g * D
    have hD'1 : 1 ≤ D' := by dsimp [D']; exact Nat.mul_pos (Nat.mul_pos hq0_pos hg_pos) hD1
    have hD'R1 : (1 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'1
    have hD'0 : (0 : ℝ) < (D' : ℝ) := zero_lt_one.trans_le hD'R1
    have hqg_le : ((q₀ * g : ℕ) : ℝ) ≤ 2 * (Real.log (2 + x)) ^ 3 := by
      have hgR : (g : ℝ) ≤ Real.log (2 + x) := (by exact_mod_cast hg_le_d0 : (g : ℝ) ≤ (d₀ : ℝ)).trans hd₀_log
      push_cast
      calc (q₀ : ℝ) * (g : ℝ) ≤ (2 * (Real.log (2 + x)) ^ 2) * Real.log (2 + x) :=
            mul_le_mul hq0_le hgR (Nat.cast_nonneg g) (by positivity)
        _ = 2 * (Real.log (2 + x)) ^ 3 := by ring
    have hlog2t_nn : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
    have hD'_le : (D' : ℝ) ≤ 2 * (Real.log (2 + x)) ^ 3 * x ^ (1 / 2 - ν) := by
      have hcast : (D' : ℝ) = ((q₀ * g : ℕ) : ℝ) * (D : ℝ) := by dsimp [D']; push_cast; ring
      rw [hcast]
      exact mul_le_mul hqg_le hD_le (Nat.cast_nonneg D) (by positivity)
    have hD'_le_pow : (D' : ℝ) ≤ x ^ (1 / 2 - 31 * ν / 32) := by
      calc (D' : ℝ) ≤ 2 * (Real.log (2 + x)) ^ 3 * x ^ (1 / 2 - ν) := hD'_le
        _ ≤ x ^ (ν / 32) * x ^ (1 / 2 - ν) := by gcongr
        _ = x ^ (1 / 2 - 31 * ν / 32) := by rw [← Real.rpow_add hx0]; congr 1; ring
    have hD'_lo : x ^ (1 / 2 - ν) / 2 ≤ (D' : ℝ) := by
      have h1 : (D : ℝ) ≤ (D' : ℝ) := by
        have : D ≤ D' := Nat.le_mul_of_pos_left D (Nat.mul_pos hq0_pos hg_pos)
        exact_mod_cast this
      linarith
    have hD'wide : (40 : ℝ) * (D' : ℝ) ≤ x := by
      have := mul_le_mul_of_nonneg_left hD'_le (by norm_num : (0 : ℝ) ≤ 40)
      linarith [h40_le]
    have hD'sq : (D' : ℝ) * (D' : ℝ) ≤ x := by
      rw [← pow_two]
      exact (pow_le_pow_left₀ hD'0.le hD'_le 2).trans hsq_le
    have hD'x : (D' : ℝ) ≤ x := by linarith
    let m := classTypeIHaarMass q₀ r₀ r P w
    let F_ker (Y : ℝ) (d : ℕ) := classTypeIBaseKernel q₀ r₀ Q (typeISieveModulusWeight r P) m w Y (g * d)
    have hCentered (Y : ℝ) (hY : Y = x ∨ Y = Yref) :
        (∑ d ∈ Finset.Ioc 0 D, ‖F_ker Y d‖) ≤
          (K_main * x ^ (ν / 8)) * (typeIEnergyLoss D' P' Y * typeISpectralScale D' Y (1 / 4)) := by
      have hXY : x ≤ Y := by rcases hY with hYx_eq | hYr_eq; exacts [hYx_eq ▸ le_rfl, hYr_eq ▸ hYref_ge_x]
      have hYx : Y ≤ x ^ (3 : ℕ) := by
        rcases hY with hYx_eq | hYr_eq
        · rw [hYx_eq, ← Real.rpow_natCast]; simpa only [Real.rpow_one] using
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
          exact h1.trans (hlogx4_le.trans
            ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])).trans_eq (Real.rpow_natCast x 2)))
        · have hEq : R = 2 * x ^ (ν / 16) := by
            dsimp only [R]; rw [hYr_eq]; dsimp only [Yref, classTypeIRefScale, P']; field_simp [hP'0.ne']
          rw [hEq]
          calc 2 * x ^ (ν / 16) ≤ x ^ (1 : ℕ) * x ^ (ν / 16) := by
                rw [pow_one]; gcongr; linarith
            _ = x ^ (1 + ν / 16) := by rw [pow_one, Real.rpow_add hx0, Real.rpow_one]
            _ ≤ x ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
      let Z₀ := 1 + Y / (D' : ℝ) ^ 2
      have hZ₀ : 1 ≤ Z₀ := le_add_of_nonneg_right (div_nonneg hY0.le (sq_nonneg _))
      have hZ : Y ≤ Z₀ * (D' : ℝ) * (D' : ℝ) := by
        dsimp only [Z₀]
        rw [show (1 + Y / (D' : ℝ) ^ 2) * (D' : ℝ) * (D' : ℝ) = Y + (D' : ℝ) ^ 2 by field_simp [hD'0.ne']; ring]
        exact le_add_of_nonneg_right (sq_nonneg _)
      let S_lvl : Finset ℕ := (Finset.Ioc 0 D).image (fun d => q₀ * (g * d))
      have hS_inj : Set.InjOn (fun d => q₀ * (g * d)) (Finset.Ioc 0 D : Set ℕ) :=
        fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hg_pos (Nat.eq_of_mul_eq_mul_left hq0_pos h)
      have hS_card : S_lvl.card ≤ D' := by
        have h1 : S_lvl.card ≤ (Finset.Ioc 0 D).card := Finset.card_image_le
        rw [Nat.card_Ioc, Nat.sub_zero] at h1
        exact h1.trans (Nat.le_mul_of_pos_left D (Nat.mul_pos hq0_pos hg_pos))
      have hS_sub : S_lvl ⊆ Finset.Ioc 0 D' := by
        intro q hq
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hd0, hdD⟩ := Finset.mem_Ioc.mp hd
        refine Finset.mem_Ioc.mpr ⟨Nat.mul_pos hq0_pos (Nat.mul_pos hg_pos hd0), ?_⟩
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
          rw [← mul_assoc]; exact Nat.mul_div_cancel_left d (Nat.mul_pos hq0_pos hg_pos)
        simp only [F_lvl, hdiv]
      rw [hF_sum_eq]
      have hF_pt (q : ℕ) (hq : q ∈ S_lvl) :
          ‖F_lvl q‖ ≤ (AK * L_log * x ^ (3 * ε)) * Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ) *
            (Real.sqrt (EL q) * Real.sqrt (ER q)) := by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
        have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
        have hgd0 : 0 < g * d := Nat.mul_pos hg_pos hd0
        have hdiv : q₀ * (g * d) / (q₀ * g) = d := by
          rw [← mul_assoc]; exact Nat.mul_div_cancel_left d (Nat.mul_pos hq0_pos hg_pos)
        change ‖F_ker Y (q₀ * (g * d) / (q₀ * g))‖ ≤ _
        rw [hdiv]
        have hId_ker := congrArg (fun z : ℂ => ‖z‖)
          (class_typeI_kernel_identification hq0_ge2 hgd0 hr₀_lt hr hr₂ hP1 hY0 w hws)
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
        have hcomb : (1 + Real.log P) * (1 + Real.log Y) * ((D' : ℝ) * (D' : ℝ)) ^ ε ≤ L_log * x ^ (3 * ε) := by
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
    have hTri (d : ℕ) (hd : d ∈ Finset.Ioc 0 D) :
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
        intro k hk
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
        exact h1.trans hlogx4_le
      have hP'xD : P' / (x * (D' : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos hx0 hD'0)]
        have h1 : P' ≤ 2 * (Real.log (2 + x)) ^ 2 * x ^ (13231 / 10000 : ℝ) := by
          dsimp [P']; gcongr
        calc P' ≤ x ^ (ν / 32) * x ^ (13231 / 10000 : ℝ) := by
              have h2l : 2 * (Real.log (2 + x)) ^ 2 ≤ x ^ (ν / 32) := by
                have h2t1 : 1 ≤ Real.log (2 + x) := by
                  have : Real.exp 1 ≤ 2 + x := by linarith [Real.exp_one_lt_d9]
                  exact (Real.le_log_iff_exp_le (by linarith)).mpr this
                have : (Real.log (2 + x)) ^ 2 ≤ (Real.log (2 + x)) ^ 3 := by
                  nlinarith [sq_nonneg (Real.log (2 + x))]
                linarith
              exact h1.trans (mul_le_mul_of_nonneg_right h2l (by positivity))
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
          _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (x ^ (ν / 32)) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
          _ = 2 * x ^ (ν / 64) := by
              rw [← Real.rpow_mul hx0.le, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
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
          _ = (16 : ℝ) ^ (1 / 4 : ℝ) * (x ^ (2 * ν)) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
          _ = 2 * x ^ (ν / 2) := by
              rw [← Real.rpow_mul hx0.le, show (16 : ℝ) ^ (1 / 4 : ℝ) = 2 by
                rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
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
                  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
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
          have hmul := mul_le_mul_of_nonneg_left hSub (show 0 ≤ (x / Yref) * ((D' : ℝ) * Yref ^ (1 / 2 : ℝ)) by positivity)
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
      class_typeI_poisson_tail_bound hr hν hx10 hq0_pos hr₀_lt hP0 w hA_pois' hD_le hP'2 hYref_ge_x
    calc _ ≤ (∑ d ∈ Finset.Ioc 0 D, ‖F_ker x d‖) +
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
  have hd0_card : (d₀.divisors.card : ℝ) ≤ Real.log (2 + x) := by
    have h1 : d₀.divisors.card ≤ d₀ := by
      have hsub : d₀.divisors ⊆ Finset.Icc 1 d₀ := fun g hg =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg)⟩
      exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast h1 : (d₀.divisors.card : ℝ) ≤ (d₀ : ℝ)).trans hd₀_log
  have hqd0 : (q₀ : ℝ) * (d₀.divisors.card : ℝ) ≤ x ^ (ν / 32) := by
    calc (q₀ : ℝ) * (d₀.divisors.card : ℝ)
        ≤ (2 * (Real.log (2 + x)) ^ 2) * Real.log (2 + x) :=
          mul_le_mul hq0_le hd0_card (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (Real.log (2 + x)) ^ 3 := by ring
      _ ≤ x ^ (ν / 32) := hlog2t_le
  calc (q₀ : ℝ) * ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime q₀),
          |∑ k ∈ Q.filter (fun k => d ∣ k), fsixWindowWeight r P k * hybridClassError q₀ r₀ w x k|
      ≤ (q₀ : ℝ) * ∑ g ∈ d₀.divisors, ∑ d ∈ Finset.Ioc 0 D,
          |∑ k ∈ Q.filter (fun k => g * d ∣ k),
            fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| :=
        mul_le_mul_of_nonneg_left hmoeb_bound hq0_Rpos.le
    _ ≤ (q₀ : ℝ) * ∑ _g ∈ d₀.divisors,
          ((16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (1 - ν / 4)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfixed_g) hq0_Rpos.le
    _ = ((q₀ : ℝ) * (d₀.divisors.card : ℝ)) *
          ((16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (1 - ν / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ x ^ (ν / 32) * ((16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois + 1) * x ^ (1 - ν / 4)) := by
        have hpos : 0 ≤ (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (1 - ν / 4) := by positivity
        have hstep1 := mul_le_mul_of_nonneg_right hqd0 hpos
        refine hstep1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0.le _)
        nlinarith [Real.rpow_pos_of_pos hx0 (1 - ν / 4)]
    _ = ((16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois + 1) * x ^ (-(ν / 8))) *
          x ^ (1 - 3 * ν / 32) := by
        have heq : x ^ (ν / 32) * x ^ (1 - ν / 4) = x ^ (-(ν / 8)) * x ^ (1 - 3 * ν / 32) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
        calc _ = (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois + 1) *
                  (x ^ (ν / 32) * x ^ (1 - ν / 4)) := by ring
          _ = _ := by rw [heq]; ring
    _ ≤ 1 * x ^ (1 - 3 * ν / 32) := mul_le_mul_of_nonneg_right hK_step (Real.rpow_nonneg hx0.le _)
    _ ≤ x ^ (1 - ν / 16) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])

end Conjectures.QuadraticPrimes.RedAForcedClass
end

/-! === Part5_ClassTypeII_Core.lean === -/

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff MatrixGroups Topology ComplexConjugate
open Finset MeasureTheory MeasureTheory.Measure Set Filter Matrix
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

namespace Conjectures.QuadraticPrimes.RedAForcedTypeII

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

local instance : Countable SL2Z := by
  let _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

local instance : IsIsometricSMul effectiveModularGroup UpperHalfPlane :=
  effective_modular_isometric_smul

local instance : ContinuousConstSMul effectiveModularGroup UpperHalfPlane :=
  effective_modular_continuous_const_smul

local instance (q : ℕ) : ContinuousConstSMul (effectiveGamma0 q) UpperHalfPlane :=
  effective_gamma0_continuous_const_smul q

local instance : ProperlyDiscontinuousSMul effectiveModularGroup UpperHalfPlane :=
  effective_modular_properly_discontinuous

local instance (q : ℕ) : ProperlyDiscontinuousSMul (effectiveGamma0 q) UpperHalfPlane :=
  effective_gamma0_properly_discontinuous q

def diagonalSkewFrame (r : ℝ) (hr : 0 < r) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.sqrt r, 0; 0, (Real.sqrt r)⁻¹], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne']⟩


theorem cast_harmonic_le (m : ℕ) :
    (∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) ≤ 1 + Real.log (m : ℝ) := by
  simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_one, Nat.cast_add, Nat.cast_one, one_div] using harmonic_le_one_add_log m


noncomputable def detOneHeegnerDistance (c b : ℕ) : ℝ :=
  ((b : ℝ) ^ 2 + ((c : ℝ) - 1) ^ 2) / (4 * (c : ℝ))


def rootLowerTranslation {q : ℕ} (r : Fin q) : SL2Z := lowerTranslation (r.val : ℤ)


def heegnerGramParameters (g : SL2Z) : ℕ × ℕ :=
  ((gramMatrix g 1 1).toNat, (gramMatrix g 0 1).natAbs)


def realHeegnerMatrix (g : SL2Z) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g


def rootLevelKernelEnergy (q : ℕ) (F : SL2Z → ℝ) : ℝ :=
  ∑ r ∈ LpfBaselineRootPhases.quadraticRoots q, ∑ s ∈ LpfBaselineRootPhases.quadraticRoots q,
    ∑' γ : CongruenceSubgroup.Gamma0 q, F ((rootLowerTranslation r)⁻¹ * γ.val * rootLowerTranslation s)


theorem sum_weights_by_fibers {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (f : ι → κ) (w b : κ → ℝ)
    (hMap : (S : Set ι).MapsTo f T) (hW : ∀ v ∈ T, 0 ≤ w v)
    (hB : ∀ v ∈ T, ((S.filter (fun a => f a = v)).card : ℝ) ≤ b v) :
    (∑ a ∈ S, w (f a)) ≤ ∑ v ∈ T, b v * w v := by
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [Finset.sum_congr rfl (fun a ha => congrArg w (Finset.mem_filter.mp ha).2)]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hB v hv) (hW v hv)


theorem sl2_diagonal_entries_of_triangular (g : SL2Z)
    (hg : g 0 1 = 0 ∨ g 1 0 = 0) :
    (g 0 0 = 1 ∨ g 0 0 = -1) ∧ g 1 1 = g 0 0 := by
  have hd := sl2_det_coordinates g
  have had : g 0 0 * g 1 1 = 1 := by rcases hg with h | h <;> simpa [h] using hd
  have he : (g 0 0).natAbs * (g 1 1).natAbs = 1 := by rw [← Int.natAbs_mul, had]; rfl
  have ha : (g 0 0).natAbs = (1 : ℤ).natAbs := Nat.dvd_one.mp ⟨(g 1 1).natAbs, he.symm⟩
  have hs := Int.natAbs_eq_natAbs_iff.mp ha
  refine ⟨hs, ?_⟩
  rcases hs with h | h
  · simpa [h] using had
  · rw [h] at had ⊢
    simpa only [neg_mul, one_mul, neg_eq_iff_eq_neg] using had


def boundedSignedEntries (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)


theorem mem_bounded_signed_entries {B : ℕ} {b : ℤ} :
    b ∈ boundedSignedEntries B ↔ b.natAbs ≤ B := by
  rw [boundedSignedEntries, Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]


theorem signed_nonzero_harmonic_le (B : ℕ) :
    (∑ b ∈ (boundedSignedEntries B).filter (· ≠ 0), ((b.natAbs : ℕ) : ℝ)⁻¹) ≤
      2 * (1 + Real.log (B : ℝ)) := by
  classical
  let S := (boundedSignedEntries B).filter (· ≠ 0)
  let f (b : ℤ) := b.natAbs - 1
  let w (k : ℕ) := ((k : ℝ) + 1)⁻¹
  have hadd (b : ℤ) (hb : b ∈ S) : f b + 1 = b.natAbs :=
    Nat.sub_add_cancel (Int.natAbs_pos.mpr (Finset.mem_filter.mp hb).2)
  have hMap (b : ℤ) (hb : b ∈ S) : f b ∈ Finset.range B := Finset.mem_range.mpr (by
    have hZ := mem_bounded_signed_entries.mp (Finset.mem_filter.mp hb).1
    have hf := hadd b hb
    omega)
  have hfib (k : ℕ) (_hk : k ∈ Finset.range B) : ((S.filter (fun b => f b = k)).card : ℝ) ≤ 2 := by
    have hC : (S.filter (fun b => f b = k)).card ≤ ({((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ)} : Finset ℤ).card := by
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hbs, hbf⟩ := Finset.mem_filter.mp hb
      have hN := hadd b hbs
      rw [hbf] at hN
      have he : b.natAbs = ((k + 1 : ℕ) : ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hN.symm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using Int.natAbs_eq_natAbs_iff.mp he
    exact_mod_cast hC.trans ((Finset.card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ b ∈ S, w (f b) := Finset.sum_congr rfl fun b hb => by
      unfold w
      rw [← Nat.cast_one, ← Nat.cast_add, hadd b hb]
    _ ≤ ∑ k ∈ Finset.range B, 2 * w k :=
      sum_weights_by_fibers S _ f w (fun _ => 2) hMap (fun _ _ => by unfold w; positivity) hfib
    _ ≤ 2 * (1 + Real.log (B : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [w, one_div] using cast_harmonic_le B) (by norm_num)


theorem typeI_off_diagonal_kernel_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℕ × SL2Z)) (Z V : ℕ),
      (∀ p ∈ S, (p.2 0 0).natAbs + (p.2 1 1).natAbs ≤ Z ∧
        p.2 0 1 ≠ 0 ∧ p.2 1 0 ≠ 0 ∧ (p.2 1 0).natAbs ≤ V ∧ (p.1 : ℤ) ∣ p.2 1 0) →
      (∑ p ∈ S, (1 + ((p.2 0 0).natAbs : ℝ) + ((p.2 1 1).natAbs : ℝ))⁻¹) ≤
        C * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (V : ℝ) ^ ε := by
  classical
  obtain ⟨C, hC, hS⟩ := sl2_off_diagonal_weighted_level_count hε
  refine ⟨C, hC, fun S Z V h => ?_⟩
  let T := S.image Prod.snd
  let W (g : SL2Z) := (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))⁻¹
  let b (g : SL2Z) := ((g 1 0).natAbs.divisors.card : ℝ)
  have hF (g : SL2Z) (_ : g ∈ T) : ((S.filter (fun p => p.2 = g)).card : ℝ) ≤ b g := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hp
      have hD : (p.1 : ℤ) ∣ g 1 0 := hpg ▸ (h p hpS).2.2.2.2
      have h₀ : g 1 0 ≠ 0 := hpg ▸ (h p hpS).2.2.1
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hD), Int.natAbs_ne_zero.mpr h₀⟩
    · intro p hp q hq hpq
      exact Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hGeom (g : SL2Z) (hg : g ∈ T) :
      (g 0 0).natAbs + (g 1 1).natAbs ≤ Z ∧ g 0 0 * g 1 1 ≠ 1 ∧ (g 1 0).natAbs ≤ V := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hDiag, hb, hc, hV, _⟩ := h p hp
    refine ⟨hDiag, ?_, hV⟩
    intro had
    have hdet := sl2_det_coordinates p.2
    rw [had, sub_eq_self] at hdet
    exact (mul_ne_zero hb hc) hdet
  have hCollect := sum_weights_by_fibers S T Prod.snd W b (fun _ hp => Finset.mem_image_of_mem _ hp)
    (fun _ _ => by unfold W; positivity) hF
  exact hCollect.trans (by simpa only [b, W, div_eq_mul_inv] using hS T Z V hGeom)


def skewedMatrixHeight (R : ℝ) (g : SL2Z) : ℝ :=
  (((g 0 0 : ℤ) : ℝ) ^ 2 + (((g 0 1 : ℤ) : ℝ) / R) ^ 2 + (R * ((g 1 0 : ℤ) : ℝ)) ^ 2 +
    ((g 1 1 : ℤ) : ℝ) ^ 2 - 2) / 4


theorem skew_matrix_envelope_branch {R : ℝ} (hR : 0 < R) (g : SL2Z) :
    let W := (Real.sqrt (1 + skewedMatrixHeight R g))⁻¹
    W ≤ 5 * (1 + ((g 0 1).natAbs : ℝ) / R)⁻¹ ∧
    W ≤ 5 * (1 + R * ((g 1 0).natAbs : ℝ))⁻¹ ∧
    W ≤ 5 * (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))⁻¹ := by
  have hd := sl2_det_coordinates g
  have hd' : ((g 0 0 : ℤ) : ℝ) * ((g 1 1 : ℤ) : ℝ) - ((g 0 1 : ℤ) : ℝ) * ((g 1 0 : ℤ) : ℝ) = 1 := by exact_mod_cast hd
  have hAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs z).symm
    simpa only [Int.cast_natCast, Int.cast_abs] using h
  have h := (skew_kernel_entry_majorant hR hd').2.2
  rw [abs_div, abs_mul, abs_of_pos hR] at h
  simp only [hAbs] at h
  change (Real.sqrt (1 + skewedMatrixHeight R g))⁻¹ ≤ _ at h
  dsimp only
  refine ⟨h.trans ?_, h.trans ?_, h.trans ?_⟩ <;> rw [← div_eq_mul_inv] <;>
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) <;>
    linarith only [Nat.cast_nonneg (α := ℝ) (g 0 0).natAbs, Nat.cast_nonneg (α := ℝ) (g 1 1).natAbs,
      show 0 ≤ ((g 0 1).natAbs : ℝ) / R by positivity, show 0 ≤ R * ((g 1 0).natAbs : ℝ) by positivity]


theorem typeI_radius_support_entries {R : ℝ} (hR : 0 < R) {D : ℕ} (hD : 1 ≤ D)
    (g : SL2Z) (hU : skewedMatrixHeight R g ≤ (D : ℝ) ^ 2) :
    (g 0 0).natAbs + (g 1 1).natAbs ≤ 6 * D ∧
      (g 0 1).natAbs ≤ ⌊3 * R * (D : ℝ)⌋₊ ∧
      (g 1 0).natAbs ≤ ⌊3 * (D : ℝ) / R⌋₊ := by
  let a : ℝ := (g 0 0 : ℤ)
  let b : ℝ := (g 0 1 : ℤ)
  let c : ℝ := (g 1 0 : ℤ)
  let d : ℝ := (g 1 1 : ℤ)
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₂ : 1 ≤ (D : ℝ) ^ 2 := one_le_pow₀ hD₁
  have hSum : a ^ 2 + (b / R) ^ 2 + (R * c) ^ 2 + d ^ 2 ≤ 6 * (D : ℝ) ^ 2 := by
    change (a ^ 2 + (b / R) ^ 2 + (R * c) ^ 2 + d ^ 2 - 2) / 4 ≤ (D : ℝ) ^ 2 at hU
    linarith only [hU, hD₂]
  have hEntry (v : ℝ) (hv : v ^ 2 ≤ 6 * (D : ℝ) ^ 2) : |v| ≤ 3 * (D : ℝ) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    nlinarith only [hv, sq_nonneg (D : ℝ)]
  have ha := hEntry a (by linarith only [hSum, sq_nonneg (b / R), sq_nonneg (R * c), sq_nonneg d])
  have hb := hEntry (b / R) (by linarith only [hSum, sq_nonneg a, sq_nonneg (R * c), sq_nonneg d])
  have hc := hEntry (R * c) (by linarith only [hSum, sq_nonneg a, sq_nonneg (b / R), sq_nonneg d])
  have hd := hEntry d (by linarith only [hSum, sq_nonneg a, sq_nonneg (b / R), sq_nonneg (R * c)])
  have hb' : |b| ≤ 3 * R * D := by
    rw [abs_div, abs_of_pos hR] at hb
    exact ((div_le_iff₀ hR).mp hb).trans_eq (by ring)
  have hc' : |c| ≤ 3 * (D : ℝ) / R := by
    rw [abs_mul, abs_of_pos hR, mul_comm] at hc
    exact (le_div_iff₀ hR).mpr hc
  have castAbs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs z)
    simpa only [Int.cast_natCast, Int.cast_abs] using h
  constructor
  · have h : ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ) ≤ (6 : ℝ) * D := by
      rw [castAbs, castAbs]
      change |a| + |d| ≤ _
      linarith only [ha, hd]
    exact_mod_cast h
  · exact ⟨Nat.le_floor (by rw [castAbs]; exact hb'), Nat.le_floor (by rw [castAbs]; exact hc')⟩


def sl2BoxCoordinates (g : SL2Z) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((g 0 0, g 0 1), (g 1 0, g 1 1))


theorem sl2_box_coordinates_injective : Function.Injective sl2BoxCoordinates := by
  intro g h he
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) he
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2) he
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) he
  · exact congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.2) he


def signedSL2CoordinateBox (A B C : ℕ) : Set SL2Z :=
  sl2BoxCoordinates ⁻¹'
    ((Set.Icc (-(A : ℤ)) (A : ℤ) ×ˢ Set.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
      (Set.Icc (-(C : ℤ)) (C : ℤ) ×ˢ Set.Icc (-(A : ℤ)) (A : ℤ)))


theorem signed_sl2_coordinate_box_finite (A B C : ℕ) : (signedSL2CoordinateBox A B C).Finite := by
  unfold signedSL2CoordinateBox
  apply Set.Finite.preimage sl2_box_coordinates_injective.injOn
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))


theorem mem_signed_sl2_coordinate_box_of_radius {D : ℕ} {R : ℝ} (hD : 1 ≤ D) (hR : 0 < R)
    {g : SL2Z} (hU : skewedMatrixHeight R g ≤ (D : ℝ) ^ 2) :
    g ∈ signedSL2CoordinateBox (6 * D) ⌊3 * R * (D : ℝ)⌋₊ ⌊3 * (D : ℝ) / R⌋₊ := by
  obtain ⟨hAD, hB, hC⟩ := typeI_radius_support_entries hR hD g hU
  have hIn (z : ℤ) (A : ℕ) (h : z.natAbs ≤ A) : z ∈ Set.Icc (-(A : ℤ)) (A : ℤ) := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  unfold signedSL2CoordinateBox
  rw [Set.mem_preimage]
  exact ⟨⟨hIn _ _ ((Nat.le_add_right _ _).trans hAD), hIn _ _ hB⟩,
    ⟨hIn _ _ hC, hIn _ _ ((Nat.le_add_left _ _).trans hAD)⟩⟩


theorem dyadic_smooth_envelope_scalar {R : ℝ} (g : RealSL2) :
    let C := (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)
    dyadicReferenceSmoothEnvelope R g ≤ C * (Real.sqrt (1 + frameRadialInvariant g))⁻¹ := by
  intro C
  let u := frameRadialInvariant g
  have hu : 0 ≤ u := hyperbolic_pair_invariant_nonneg _ _
  have hc : 0 ≤ ∑' i, angularReferenceWeight i := tsum_nonneg (fun i => sq_nonneg _)
  change (∑' i, angularReferenceWeight i) *
    (14 * Real.pi * Real.sqrt (360 / (1 + u))) * Real.smoothTransition (2 - u / (720 * R ^ 2)) ≤ _
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 360)]
  refine (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)).trans_eq ?_
  dsimp only [C]
  rw [div_eq_mul_inv]
  ring


theorem dyadic_smooth_envelope_zero_of_large {R : ℝ} (hR : 1 ≤ R)
    {g : RealSL2} (h : 1440 * R ^ 2 ≤ frameRadialInvariant g) :
    dyadicReferenceSmoothEnvelope R g = 0 := by
  have hD : 0 < 720 * R ^ 2 := by positivity
  have hC : 2 ≤ frameRadialInvariant g / (720 * R ^ 2) := (le_div_iff₀ hD).mpr (by linarith only [h])
  simp only [dyadicReferenceSmoothEnvelope, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hC), mul_zero]


def dyadicEnvelopeCoefficient : ℝ :=
  1 + (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)


theorem dyadic_envelope_coefficient_pos : 0 < dyadicEnvelopeCoefficient := by
  have h : 0 ≤ ∑' i, angularReferenceWeight i := tsum_nonneg (fun i => sq_nonneg _)
  unfold dyadicEnvelopeCoefficient
  positivity


theorem dyadic_envelope_div_coefficient_le {R : ℝ} (g : RealSL2) :
    dyadicReferenceSmoothEnvelope R g / dyadicEnvelopeCoefficient ≤ (Real.sqrt (1 + frameRadialInvariant g))⁻¹ := by
  let L := (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)
  let K := (Real.sqrt (1 + frameRadialInvariant g))⁻¹
  have hL : L ≤ dyadicEnvelopeCoefficient := by dsimp only [L, dyadicEnvelopeCoefficient]; linarith
  exact (div_le_iff₀ dyadic_envelope_coefficient_pos).mpr
    ((dyadic_smooth_envelope_scalar (R := R) g).trans
      ((mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ K)).trans_eq (mul_comm _ _)))


theorem frame_radial_real_heegner (g : SL2Z) :
    frameRadialInvariant (realHeegnerMatrix g) =
      detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 := by
  unfold frameRadialInvariant
  exact (hyperbolic_pair_invariant_swap _ _).trans (heegner_frame_distance_eq g)


theorem frame_radial_real_skew {r : ℝ} (hr : 0 < r) (g : SL2Z) :
    let D := diagonalSkewFrame r hr
    frameRadialInvariant (D⁻¹ * realHeegnerMatrix g * D) = skewedMatrixHeight r g := by
  intro D
  unfold frameRadialInvariant
  rw [hyperbolic_pair_invariant_swap]
  exact sl2_conjugated_radius_eq_skew_entries hr (realHeegnerMatrix g)


theorem periodized_reference_envelope_eq_sum (q : ℕ) {R : ℝ} (x y : RealSL2) :
    periodizedReferenceEnvelope q R (x, y) =
      ∑' γ : CongruenceSubgroup.Gamma0 q, dyadicReferenceSmoothEnvelope R (x⁻¹ * gamma0RealMatrix q γ * y) := by
  simp only [periodizedReferenceEnvelope, centeredAutomorphicKernel, sub_zero, ← Complex.ofReal_tsum,
    Complex.ofReal_re]


theorem finite_point_reference_energy_nonnegative {ι : Type*} (q : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (I : Finset ι) (x : ι → RealSL2) (a : ι → ℂ) : 0 ≤ finitePointReferenceEnergy q R I x a := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ ‖a i‖ * ‖a j‖ * periodizedReferenceEnvelope q R (x i, x j)
  rw [periodized_reference_envelope_eq_sum]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (tsum_nonneg fun γ => (dyadic_reference_smooth_envelope_properties hR).2.2 _ |>.1)


theorem finite_root_reference_eq_level_energy (q : ℕ) (R : ℝ) :
    finitePointReferenceEnergy q R (quadraticRoots q) (fun r => realHeegnerMatrix (rootLowerTranslation r)) (fun _ => 1) =
      rootLevelKernelEnergy q (fun g => dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g)) := by
  unfold finitePointReferenceEnergy rootLevelKernelEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_one, one_mul, one_mul, periodized_reference_envelope_eq_sum]
  apply tsum_congr
  intro γ
  simp only [realHeegnerMatrix, gamma0RealMatrix, MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_inv]


theorem finite_root_reference_normalized_support {R : ℝ} (hR : 1 ≤ R) {Z : ℕ}
    (hZ : 1440 * R ^ 2 ≤ (Z : ℝ)) :
    let W (g : SL2Z) := dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g) / dyadicEnvelopeCoefficient
    ∃ A : Finset SL2Z, (∀ g ∉ A, W g = 0) ∧ ∀ g ∈ A,
      0 ≤ W g ∧ W g ≤ heegnerDetOneKernel (heegnerGramParameters g).1 (heegnerGramParameters g).2 ∧
        detOneHeegnerDistance (heegnerGramParameters g).1 (heegnerGramParameters g).2 ≤ (Z : ℝ) := by
  classical
  intro W
  have hEq (g : SL2Z) : W g ≠ 0 →
      frameRadialInvariant (realHeegnerMatrix g) ≤ (Z : ℝ) := by
    intro hz
    by_contra! h
    exact hz (by dsimp only [W]; rw [dyadic_smooth_envelope_zero_of_large hR (hZ.trans h.le), zero_div])
  let S := {g : SL2Z | frameRadialInvariant (realHeegnerMatrix g) ≤ (Z : ℝ)}
  have hEmb : Topology.IsClosedEmbedding realHeegnerMatrix := Int.isClosedEmbedding_coe_real.specialLinearGroup_map
  have hCS : IsCompact S := hEmb.isCompact_preimage (isCompact_sl2_radial_support (by positivity : (0 : ℝ) ≤ Z))
  refine ⟨hCS.finite_of_discrete.toFinset, fun g hg => ?_, fun g hg => ?_⟩
  · by_contra hn
    exact hg (hCS.finite_of_discrete.mem_toFinset.mpr (hEq g hn))
  · have h : g ∈ S := hCS.finite_of_discrete.mem_toFinset.mp hg
    have h₀ := (dyadic_reference_smooth_envelope_properties hR).2.2 (realHeegnerMatrix g) |>.1
    have hB := dyadic_envelope_div_coefficient_le (R := R) (realHeegnerMatrix g)
    unfold frameRadialInvariant at hB
    rw [hyperbolic_pair_invariant_swap] at hB
    exact ⟨div_nonneg h₀ dyadic_envelope_coefficient_pos.le, hB.trans_eq (heegner_frame_envelope_eq g),
      (frame_radial_real_heegner g) ▸ h⟩


theorem finite_root_reference_normalized_energy (q : ℕ) (R : ℝ) :
    finitePointReferenceEnergy q R (quadraticRoots q) (fun r => realHeegnerMatrix (rootLowerTranslation r)) (fun _ => 1) =
      dyadicEnvelopeCoefficient *
        rootLevelKernelEnergy q (fun g => dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g) / dyadicEnvelopeCoefficient) := by
  rw [finite_root_reference_eq_level_energy]
  unfold rootLevelKernelEnergy
  simp only [Finset.mul_sum, ← tsum_mul_left]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply tsum_congr
  intro γ
  field_simp [dyadic_envelope_coefficient_pos.ne']


structure TypeIILeftLevel where
  t : ℕ
  common : ℕ
  first : ℕ
  second : ℕ
  auxiliary : ℕ
  deriving DecidableEq


def leftLevelScale (q : TypeIILeftLevel) : ℕ := q.auxiliary * q.common * q.t ^ 2


def leftShearKey (s v w : ℤ) (g : SL2Z) : ℤ :=
  s * w * g 0 0 - s * v * g 1 1 - g 1 0 + s ^ 2 * v * w * g 0 1


structure TypeIILeftPoint where
  level : TypeIILeftLevel
  v : ℤ
  w : ℤ
  relative : SL2Z
  deriving DecidableEq


def leftPointKey (p : TypeIILeftPoint) : ℤ :=
  leftShearKey (leftLevelScale p.level) p.v p.w p.relative


def leftPointCongruences (p : TypeIILeftPoint) : Prop :=
  ((leftLevelScale p.level * p.level.first : ℕ) : ℤ) ∣ p.relative 1 0 ∧
  ((leftLevelScale p.level * p.level.second : ℕ) : ℤ) ∣ leftPointKey p


def leftAuxiliaryDivides (q : TypeIILeftLevel) : Prop :=
  0 < q.auxiliary ∧ q.auxiliary ∣ q.common * q.first * q.second


structure TypeIILeftBox (L : Finset ℤ) (T N₀ N₁ N₂ Z B H : ℕ) (D : ℝ) (p : TypeIILeftPoint) : Prop where
  left_mem : p.v ∈ L
  right_mem : p.w ∈ L
  time_mem : p.level.t ∈ Finset.Icc 1 T
  common_mem : p.level.common ∈ Finset.Icc 1 N₀
  first_mem : p.level.first ∈ Finset.Icc 1 N₁
  second_mem : p.level.second ∈ Finset.Icc 1 N₂
  auxiliary_divides : leftAuxiliaryDivides p.level
  auxiliary_lower : D ≤ (p.level.auxiliary : ℝ)
  congruences : leftPointCongruences p
  diagonal_bounded : (p.relative 0 0).natAbs + (p.relative 1 1).natAbs ≤ Z
  upper_bounded : (p.relative 0 1).natAbs ≤ B
  lower_bounded : (p.relative 1 0).natAbs ≤ H
  key_bounded : (leftPointKey p).natAbs ≤ H
  level_bounded : p.level.common * p.level.first * p.level.second ≤ H


theorem typeII_diagonal_shift_coefficient_ne_zero {s b e v w : ℤ} (he : e ≠ 0)
    (h : e * (w - v) + s * v * w * b = 0) : e + s * v * b ≠ 0 := by
  have hEq : (e + s * v * b) * w = e * v := by linear_combination h
  intro h'
  rw [h', zero_mul] at hEq
  have hv := (mul_eq_zero.mp hEq.symm).resolve_left he
  simp [hv, he] at h'


theorem gamma0_frame_covolume_eq_half (q : ℕ) [NeZero q] :
    (realSL2FrameHaar (gamma0FrameDomain q)).toReal = (volume (gamma0CuspDomain q)).toReal / 2 := by
  let p (g : RealSL2) := g • UpperHalfPlane.I
  let P := p ⁻¹' gamma0CuspDomain q
  have hp : MeasurePreserving p realSL2FrameHaar (volume : Measure UpperHalfPlane) :=
    gamma0_frame_projection_measurePreserving
  have hPm : MeasurableSet P := (gamma0_cusp_domain_measurable q).preimage hp.measurable
  have hP : realSL2FrameHaar P = volume (gamma0CuspDomain q) := by
    rw [← Measure.map_apply hp.measurable (gamma0_cusp_domain_measurable q),hp.map_eq]
  have hSign : gamma0FrameEffective q (gamma0FrameSign q) = 1 := Subtype.ext effective_modular_neg_one
  have hn : MeasurePreserving (fun g : RealSL2 => -g) realSL2FrameHaar realSL2FrameHaar := by
    simpa only [neg_mul,one_mul] using measurePreserving_mul_left realSL2FrameHaar (-1 : RealSL2)
  have hN : (fun g : RealSL2 => -g) ⁻¹' gamma0FrameDomain q = P \ halfPositiveFrames := by
    ext g
    have h := gamma0_frame_projection_action q (gamma0FrameSign q) g
    rw [gamma0_frame_sign_action,hSign,one_smul] at h
    change ((-g) • UpperHalfPlane.I ∈ gamma0CuspDomain q ∧ -g ∈ halfPositiveFrames) ↔
      (g • UpperHalfPlane.I ∈ gamma0CuspDomain q ∧ g ∉ halfPositiveFrames)
    rw [h,half_positive_frames_neg]
  have hMeas := hPm.inter half_positive_frames_measurable
  have hEq : realSL2FrameHaar (P \ halfPositiveFrames) = realSL2FrameHaar (gamma0FrameDomain q) := by
    have h := hn.measure_preimage (s := gamma0FrameDomain q) hMeas.nullMeasurableSet
    rwa [hN] at h
  have hTotal := measure_inter_add_sdiff (μ := realSL2FrameHaar) P half_positive_frames_measurable
  change realSL2FrameHaar (gamma0FrameDomain q) + realSL2FrameHaar (P \ halfPositiveFrames) = realSL2FrameHaar P at hTotal
  rw [hEq,hP] at hTotal
  have hFin := (gamma0_frame_fundamental_domain q).2.ne
  have hReal := congrArg ENNReal.toReal hTotal
  rw [ENNReal.toReal_add hFin hFin] at hReal
  linarith only [hReal]


theorem gamma0_frame_covolume_real_lower (q : ℕ) [NeZero q] :
    (q : ℝ) / 32 ≤ (realSL2FrameHaar (gamma0FrameDomain q)).toReal := by
  obtain ⟨E,hE,hLower⟩ := effective_gamma0_covolume_lower (NeZero.pos q)
  obtain ⟨hD,hFin⟩ := gamma0_cusp_domain_fundamental q
  rw [hE.measure_eq hD] at hLower
  have hBound := ENNReal.toReal_mono hFin.ne hLower
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at hBound
  rw [gamma0_frame_covolume_eq_half]
  linarith only [hBound]


def typeIIPairRootBox (q : ℕ) (T : Finset ℕ) (S : Finset ℤ) : Finset (ℕ × ℤ) :=
  (T.product S).filter (fun p => (p.1 : ℤ) * (q : ℤ) ∣ p.2 ^ 2 + 1)


def typeIIFourierLeftFrame (M R : ℝ) (hM : 0 < M) (hR : 0 < R) (u : ℤ) : RealSL2 :=
  (realHeegnerMatrix (lowerTranslation u))⁻¹ * diagonalSkewFrame (M / R) (div_pos hM hR)


theorem harmonic_real_sum_le (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_le_one_add_log n


abbrev SkewLowerFactors := (ℕ × ℕ × ℕ) × ℕ × ℕ


def skewLowerLevelBase (z : ℕ × ℕ × ℕ) : ℕ := z.1 ^ 2 * z.2.1 * z.2.2


theorem lower_shear_two_sided_bottom (g : SL2Z) (x y : ℤ) :
    (lowerTranslation (-y) * g * lowerTranslation x) 1 0 =
      g 1 0 - y * g 0 0 + x * g 1 1 - x * y * g 0 1 := by
  change (((lowerTranslation (-y)).val * g.val) * (lowerTranslation x).val) 1 0 = _
  simp [lowerTranslation, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> ring


theorem lower_shear_key_divisor {s n : ℕ} {v w : ℤ} {g : SL2Z}
    (hs : 0 < s) (hc : (s : ℤ) ∣ g 1 0)
    (hn : (n : ℤ) ∣ w * g 0 0 - v * g 1 1 - g 1 0 / s + s * v * w * g 0 1) :
    ((s * n : ℕ) : ℤ) ∣ leftShearKey s v w g := by
  have he : leftShearKey s v w g =
      (s : ℤ) * (w * g 0 0 - v * g 1 1 - g 1 0 / s + s * v * w * g 0 1) := by
    unfold leftShearKey
    have hm := Int.ediv_mul_cancel hc
    linear_combination hm
  rw [he, Nat.cast_mul]
  exact mul_dvd_mul_left _ hn


theorem lower_shear_key_vanishing_unique {s v w₁ w₂ : ℤ} {g₁ g₂ : SL2Z}
    (hs : s ≠ 0) (h₁ : leftShearKey s v w₁ g₁ = 0) (h₂ : leftShearKey s v w₂ g₂ = 0)
    (hc₁ : g₁ 1 0 = 0) (hc₂ : g₂ 1 0 = 0)
    (hb : g₁ 0 1 = g₂ 0 1) (ha : g₁ 0 0 = g₂ 0 0) : w₁ = w₂ ∧ g₁ = g₂ := by
  obtain ⟨hσ, hd₁⟩ := sl2_diagonal_entries_of_triangular g₁ (Or.inr hc₁)
  obtain ⟨_, hd₂⟩ := sl2_diagonal_entries_of_triangular g₂ (Or.inr hc₂)
  have hd : g₁ 1 1 = g₂ 1 1 := hd₁.trans (ha.trans hd₂.symm)
  have hg : g₁ = g₂ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc₁.trans hc₂.symm
    · exact hd
  subst g₂
  let e := g₁ 0 0
  have he : e ≠ 0 := by rcases hσ with hσ | hσ <;> simp [e, hσ]
  have hh (w : ℤ) (hw : leftShearKey s v w g₁ = 0) :
      e * (w - v) + s * v * w * g₁ 0 1 = 0 := by
    rw [leftShearKey, hc₁, hd₁] at hw
    apply (mul_eq_zero.mp (show s * (e * (w - v) + s * v * w * g₁ 0 1) = 0 by
      unfold e
      linear_combination hw)).resolve_left hs
  have hkey := typeII_diagonal_shift_coefficient_ne_zero he (hh w₁ h₁)
  have hww : (e + s * v * g₁ 0 1) * w₁ = (e + s * v * g₁ 0 1) * w₂ := by
    linear_combination hh w₁ h₁ - hh w₂ h₂
  exact ⟨mul_left_cancel₀ hkey hww, rfl⟩


theorem lower_shear_key_reduced_upper {s v w : ℤ} {e : ℕ} {g : SL2Z}
    (hs : s ≠ 0) (hes : (e : ℤ) ∣ s) (he : (e : ℤ) ∣ leftShearKey s v w g / s)
    (hc : g 1 0 = 0) : e ∣ (w - v).natAbs := by
  obtain ⟨ha, hd⟩ := sl2_diagonal_entries_of_triangular g (Or.inr hc)
  have hk : leftShearKey s v w g =
      (g 0 0 * (w - v) + s * v * w * g 0 1) * s := by
    rw [leftShearKey, hc, hd]
    ring
  rw [hk, Int.mul_ediv_cancel _ hs] at he
  have hN := ((hes.mul_right v).mul_right w).mul_right (g 0 1)
  have hh := (dvd_add_left hN).mp he
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  rcases ha with h | h
  · simpa only [h, one_mul] using hh
  · simpa only [h, neg_one_mul, dvd_neg] using hh


theorem typeii_left_both_congruences_nonzero_level_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftLevel) (g : SL2Z) (v w : ℤ) (H : ℕ),
      g 1 0 ≠ 0 → (g 1 0).natAbs ≤ H →
      (∀ q ∈ S, 0 < leftLevelScale q ∧ 0 < q.first ∧
        ((leftLevelScale q * q.first : ℕ) : ℤ) ∣ g 1 0 ∧
        leftShearKey (leftLevelScale q) v w g ≠ 0 ∧
        (q.second : ℤ) ∣ leftShearKey (leftLevelScale q) v w g ∧
        (leftShearKey (leftLevelScale q) v w g).natAbs ≤ H) →
      (S.card : ℝ) ≤ C * (H : ℝ) ^ ε := by
  obtain ⟨C, hC, hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow (show 0 < ε / 5 by positivity)
  refine ⟨C ^ 5, by positivity, fun S g v w H hc hH hS => ?_⟩
  let P := (g 1 0).natAbs.divisors
  let T := P ×ˢ P ×ˢ P ×ˢ P
  let f (q : TypeIILeftLevel) := (q.auxiliary, q.common, q.t, q.first)
  let B := C * (H : ℝ) ^ (ε / 5)
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : (P.card : ℝ) ≤ B := by
    apply (hDiv _ (Int.natAbs_pos.mpr hc)).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hH) (by positivity : 0 ≤ ε / 5)) hC.le
  have hMap (q : TypeIILeftLevel) (hq : q ∈ S) : f q ∈ T := by
    obtain ⟨_, _, hq, _, _, _⟩ := hS q hq
    have hq : leftLevelScale q * q.first ∣ (g 1 0).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq)
    have hE : (g 1 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
    have h₁ : q.auxiliary ∣ leftLevelScale q * q.first := ⟨q.common * q.t ^ 2 * q.first, by unfold leftLevelScale; ring⟩
    have h₂ : q.common ∣ leftLevelScale q * q.first := ⟨q.auxiliary * q.t ^ 2 * q.first, by unfold leftLevelScale; ring⟩
    have h₃ : q.t ∣ leftLevelScale q * q.first := ⟨q.auxiliary * q.common * q.t * q.first, by unfold leftLevelScale; ring⟩
    have h₄ : q.first ∣ leftLevelScale q * q.first := dvd_mul_left _ _
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁.trans hq, hE⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₂.trans hq, hE⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₃.trans hq, hE⟩,
          Nat.mem_divisors.mpr ⟨h₄.trans hq, hE⟩⟩⟩⟩
  have hLocal (p : ℕ × ℕ × ℕ × ℕ) : (((S.filter (fun q => f q = p)).card : ℕ) : ℝ) ≤ B := by
    let A := S.filter (fun q => f q = p)
    rcases A.eq_empty_or_nonempty with hA | ⟨q, hq⟩
    · change (A.card : ℝ) ≤ B
      rw [hA, Finset.card_empty, Nat.cast_zero]
      exact hB
    obtain ⟨hqS, hqP⟩ := Finset.mem_filter.mp hq
    let Z := leftShearKey (leftLevelScale q) v w g
    have hZ : Z ≠ 0 := (hS q hqS).2.2.2.1
    have hZH : Z.natAbs ≤ H := (hS q hqS).2.2.2.2.2
    have hCard : A.card ≤ Z.natAbs.divisors.card := by
      apply Finset.card_le_card_of_injOn TypeIILeftLevel.second
      · intro r hr
        obtain ⟨hrS, hrP⟩ := Finset.mem_filter.mp hr
        have hF := hrP.trans hqP.symm
        have hScale : leftLevelScale r = leftLevelScale q := by
          have h₁ := congrArg Prod.fst hF
          have h₂ := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) hF
          have h₃ := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) hF
          change r.auxiliary = q.auxiliary at h₁
          change r.common = q.common at h₂
          change r.t = q.t at h₃
          simp only [leftLevelScale, h₁, h₂, h₃]
        have hD := (hS r hrS).2.2.2.2.1
        rw [hScale] at hD
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hD),
          Int.natAbs_ne_zero.mpr hZ⟩
      · intro r hr k hk hSame
        have hF := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hk).2.symm
        have h₁ : r.auxiliary = k.auxiliary := congrArg Prod.fst hF
        have h₂ : r.common = k.common := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) hF
        have h₃ : r.t = k.t := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) hF
        have h₄ : r.first = k.first := congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2) hF
        cases r
        cases k
        congr
    refine (show (A.card : ℝ) ≤ Z.natAbs.divisors.card by exact_mod_cast hCard).trans ?_
    exact (hDiv _ (Int.natAbs_pos.mpr hZ)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hZH) (by positivity : 0 ≤ ε / 5)) hC.le)
  have hT : (T.card : ℝ) ≤ B ^ 4 := by
    simp only [T, Finset.card_product, Nat.cast_mul]
    convert pow_le_pow_left₀ (by positivity : 0 ≤ (P.card : ℝ)) hP 4 using 1 <;> ring
  rw [Finset.card_eq_sum_card_fiberwise hMap, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ T, B := Finset.sum_le_sum fun p _ => hLocal p
    _ = (T.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B ^ 4 * B := mul_le_mul_of_nonneg_right hT hB
    _ = C ^ 5 * (H : ℝ) ^ ε := by
      rw [← pow_succ]
      unfold B
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
      congr 1
      norm_num <;> ring


theorem typeii_left_both_nonzero_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (H Z : ℕ),
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧ 0 < leftLevelScale p.level ∧ 0 < p.level.first ∧
        leftPointCongruences p ∧ p.relative 0 1 ≠ 0 ∧ p.relative 1 0 ≠ 0 ∧
        leftPointKey p ≠ 0 ∧ (p.relative 1 0).natAbs ≤ H ∧ (leftPointKey p).natAbs ≤ H ∧
        (p.relative 0 0).natAbs + (p.relative 1 1).natAbs ≤ Z) →
      (∑ p ∈ S, (1 + ((p.relative 0 0).natAbs : ℝ) + ((p.relative 1 1).natAbs : ℝ))⁻¹) ≤
        C * (L.card : ℝ) ^ 2 * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ (2 * ε) := by
  obtain ⟨A, hA, hFib⟩ := typeii_left_both_congruences_nonzero_level_count hε
  obtain ⟨B, hB, hMat⟩ := typeI_off_diagonal_kernel_sum hε
  refine ⟨A * B, by positivity, fun S L H Z hS => ?_⟩
  let G := S.image TypeIILeftPoint.relative
  let U := L ×ˢ L
  let W (g : SL2Z) := (1 + ((g 0 0).natAbs : ℝ) + ((g 1 1).natAbs : ℝ))⁻¹
  let β := (L.card : ℝ) ^ 2 * (A * (H : ℝ) ^ ε)
  have hβ : 0 ≤ β := by unfold β; positivity
  have hMultiplicity (g : SL2Z) : (((S.filter (fun p => p.relative = g)).card : ℕ) : ℝ) ≤ β := by
    let F := S.filter (fun p => p.relative = g)
    let f (p : TypeIILeftPoint) := (p.v,p.w)
    have hMap (p : TypeIILeftPoint) (hp : p ∈ F) : f p ∈ U :=
      Finset.mem_product.mpr ⟨(hS p (Finset.mem_filter.mp hp).1).1,
        (hS p (Finset.mem_filter.mp hp).1).2.1⟩
    have hShift (z : ℤ × ℤ) : (((F.filter (fun p => f p = z)).card : ℕ) : ℝ) ≤ A * (H : ℝ) ^ ε := by
      let Fz := F.filter (fun p => f p = z)
      rcases Fz.eq_empty_or_nonempty with h₀ | ⟨p, hp⟩
      · change (Fz.card : ℝ) ≤ _
        rw [h₀, Finset.card_empty, Nat.cast_zero]
        positivity
      obtain ⟨hpG, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hpG
      have hc : g 1 0 ≠ 0 := hpg ▸ (hS p hpS).2.2.2.2.2.2.1
      have hcH : (g 1 0).natAbs ≤ H := hpg ▸ (hS p hpS).2.2.2.2.2.2.2.2.1
      let Lz := Fz.image TypeIILeftPoint.level
      have hInj : Set.InjOn TypeIILeftPoint.level (Fz : Set TypeIILeftPoint) := by
        intro p hp q hq hpq
        obtain ⟨hpG, hpZ⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqG, hqZ⟩ := Finset.mem_filter.mp hq
        have hvw := hpZ.trans hqZ.symm
        have hv : p.v = q.v := congrArg Prod.fst hvw
        have hw : p.w = q.w := congrArg Prod.snd hvw
        have hg := (Finset.mem_filter.mp hpG).2.trans (Finset.mem_filter.mp hqG).2.symm
        cases p
        cases q
        congr
      change (Fz.card : ℝ) ≤ _
      rw [← Finset.card_image_of_injOn hInj]
      apply hFib Lz g z.1 z.2 H hc hcH
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hrG, hz⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrS, hg⟩ := Finset.mem_filter.mp hrG
      obtain ⟨_,_,hs,hfirst,hcon,_,_,hnz,_,hkey,_⟩ := hS r hrS
      have hv : r.v = z.1 := congrArg Prod.fst hz
      have hw : r.w = z.2 := congrArg Prod.snd hz
      have hK : leftPointKey r = leftShearKey (leftLevelScale r.level) z.1 z.2 g := by
        unfold leftPointKey
        rw [hv,hw,hg]
      have hDiv : (r.level.second : ℤ) ∣ leftPointKey r := by
        exact (show (r.level.second : ℤ) ∣ ((leftLevelScale r.level * r.level.second : ℕ) : ℤ) by
          rw [Nat.cast_mul]
          exact dvd_mul_left _ _).trans hcon.2
      exact ⟨hs,hfirst,hg ▸ hcon.1,hK ▸ hnz,hK ▸ hDiv,hK ▸ hkey⟩
    change (F.card : ℝ) ≤ _
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    refine (Finset.sum_le_sum (fun z _ => hShift z)).trans_eq ?_
    simp only [β,U,Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul,pow_two]
  have hWeights := sum_weights_by_fibers S G TypeIILeftPoint.relative W (fun _ => β)
    (fun _ hp => Finset.mem_image_of_mem _ hp) (fun _ _ => by unfold W; positivity)
    (fun g _ => hMultiplicity g)
  let G' := G.image (fun g : SL2Z => ((1 : ℕ),g))
  have hMat' := hMat G' Z H (fun q hq => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨_,_,_,_,_,hb,hc,_,hcH,_,hZ⟩ := hS p hp
    exact ⟨hZ, hb, hc, hcH, by simp⟩)
  have hGeom : (∑ g ∈ G, W g) ≤ B * ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ ε := by
    rw [Finset.sum_image (fun a _ b _ he => congrArg Prod.snd he)] at hMat'
    exact hMat'
  calc
    _ ≤ ∑ g ∈ G, β * W g := hWeights
    _ = β * ∑ g ∈ G, W g := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hGeom hβ).trans_eq (by
      unfold β
      rw [mul_comm (2 : ℝ) ε, Real.rpow_mul (Nat.cast_nonneg H), Real.rpow_two]
      ring)


def shiftDivisorIndices (L : Finset ℤ) (N : ℕ) : Finset (Σ _ : ℤ × ℤ, ℕ) :=
  (L ×ˢ L).sigma (fun p => (Finset.Icc 1 N).filter (fun e => e ∣ (p.2 - p.1).natAbs))


theorem shift_divisor_indices_card {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset ℤ) (V N : ℕ) (hL : ∀ v ∈ L, v.natAbs ≤ V),
      ((shiftDivisorIndices L N).card : ℝ) ≤
        (L.card : ℝ) * N + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε) := by
  obtain ⟨C,hC,hBudget⟩ := typeII_pseudodiagonal_shift_divisor_sum hε
  refine ⟨C,hC,fun L V N hL => ?_⟩
  rw [shiftDivisorIndices,Finset.card_sigma,Nat.cast_sum,Finset.sum_product]
  exact hBudget L V N hL


theorem sum_upper_entry_of_uniform_fibers {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (Q : Finset κ) (b : ι → ℤ) (f : ι → κ) (B : ℕ) {R A : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : ∀ i ∈ S, (b i).natAbs ≤ B)
    (hMap : ∀ i ∈ S, f i ∈ Q)
    (hFiber : ∀ v ∈ boundedSignedEntries B, ∀ q ∈ Q,
      (((S.filter fun i => b i = v).filter fun i => f i = q).card : ℝ) ≤ A) :
    (∑ i ∈ S, (1 + ((b i).natAbs : ℝ) / R)⁻¹) ≤
      (A * Q.card) * (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  let W (v : ℤ) := (1 + (v.natAbs : ℝ) / R)⁻¹
  have hFiber' (v : ℤ) (hv : v ∈ boundedSignedEntries B) :
      ((S.filter fun i => b i = v).card : ℝ) ≤ A * Q.card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun i hi => hMap i (Finset.mem_filter.mp hi).1), Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ Q, A := Finset.sum_le_sum fun q hq => hFiber v hv q hq
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have h := sum_weights_by_fibers S (boundedSignedEntries B) b W (fun _ => A * Q.card)
    (fun i hi => mem_bounded_signed_entries.mpr (hB i hi)) (fun _ _ => by unfold W; positivity) hFiber'
  exact h.trans (by rw [← Finset.mul_sum]; exact
    mul_le_mul_of_nonneg_left (skew_upper_entry_log_bound B hR) (by positivity))


theorem nat_divisor_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (S : Finset ι) (f : ι → ℕ) {k H : ℕ}
      (hk : 0 < k) (hH : k ≤ H) (hF : ∀ i ∈ S, f i ∣ k)
      (hInj : Set.InjOn f (S : Set ι)),
      (S.card : ℝ) ≤ C * (H : ℝ) ^ ε := by
  obtain ⟨C,hC,hDiv⟩ := LpfBaselineDensity.divisor_count_le_rpow hε
  refine ⟨C,hC,fun S f k H hk hH hF hInj => ?_⟩
  have hCount := Finset.card_le_card_of_injOn f (fun i hi => Nat.mem_divisors.mpr ⟨hF i hi,hk.ne'⟩) hInj
  exact (show (S.card : ℝ) ≤ (k.divisors.card : ℝ) by exact_mod_cast hCount).trans <|
    (hDiv k hk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hH) hε.le) hC.le)


theorem left_level_members_of_box (q : TypeIILeftLevel) (T N₀ N₁ N₂ : ℕ) :
    (q.t,q.common,q.first,q.second) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂ ↔
      q.t ∈ Finset.Icc 1 T ∧ q.common ∈ Finset.Icc 1 N₀ ∧ q.first ∈ Finset.Icc 1 N₁ ∧ q.second ∈ Finset.Icc 1 N₂ := by
  simp only [Finset.mem_product]


def swapLeftLevel (q : TypeIILeftLevel) : TypeIILeftLevel :=
  ⟨q.t,q.common,q.second,q.first,q.auxiliary⟩


def leftShearSwap (p : TypeIILeftPoint) : TypeIILeftPoint :=
  ⟨swapLeftLevel p.level, -p.v, -p.w,
    lowerTranslation (-(leftLevelScale p.level : ℤ) * p.w) *
      p.relative * lowerTranslation ((leftLevelScale p.level : ℤ) * p.v)⟩


theorem left_shear_swap_bottom (p : TypeIILeftPoint) :
    (leftShearSwap p).relative 1 0 = -leftPointKey p := by
  change (lowerTranslation (-(leftLevelScale p.level : ℤ) * p.w) *
    p.relative * lowerTranslation ((leftLevelScale p.level : ℤ) * p.v)) 1 0 = _
  rw [neg_mul,lower_shear_two_sided_bottom]
  unfold leftPointKey leftShearKey
  ring


theorem left_shear_swap_upper (p : TypeIILeftPoint) :
    (leftShearSwap p).relative 0 1 = p.relative 0 1 := by
  change (((lowerTranslation (-(leftLevelScale p.level : ℤ) * p.w)).val * p.relative.val) *
    (lowerTranslation ((leftLevelScale p.level : ℤ) * p.v)).val) 0 1 = _
  simp [lowerTranslation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]


theorem left_shear_swap_involutive : Function.Involutive leftShearSwap := by
  intro p
  have hT (a b : ℤ) : lowerTranslation a * lowerTranslation b = lowerTranslation (a + b) := by
    apply Subtype.ext
    ext i j
    change ((lowerTranslation a).val * (lowerTranslation b).val) i j = (lowerTranslation (a + b)).val i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h0 : lowerTranslation 0 = (1 : SL2Z) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation]
  have hM : (leftShearSwap (leftShearSwap p)).relative = p.relative := by
    let s := (leftLevelScale p.level : ℤ)
    change lowerTranslation (-s * -p.w) *
      (lowerTranslation (-s * p.w) * p.relative * lowerTranslation (s * p.v)) *
      lowerTranslation (s * -p.v) = _
    calc
      _ = (lowerTranslation (-s * -p.w) * lowerTranslation (-s * p.w)) *
        p.relative * (lowerTranslation (s * p.v) * lowerTranslation (s * -p.v)) := by simp only [mul_assoc]
      _ = _ := by rw [hT,hT,show -s * -p.w + -s * p.w = 0 by ring,
        show s * p.v + s * -p.v = 0 by ring,h0,one_mul,mul_one]
  have hL : (leftShearSwap (leftShearSwap p)).level = p.level := by
    cases p
    rfl
  have hv : (leftShearSwap (leftShearSwap p)).v = p.v := neg_neg _
  have hw : (leftShearSwap (leftShearSwap p)).w = p.w := neg_neg _
  cases p with
  | mk q v w g =>
    rcases e : leftShearSwap (leftShearSwap ⟨q,v,w,g⟩) with ⟨q',v',w',g'⟩
    rw [e] at hL hv hw hM
    congr


theorem left_shear_swap_key (p : TypeIILeftPoint) :
    leftPointKey (leftShearSwap p) = -p.relative 1 0 := by
  have he := left_shear_swap_bottom (leftShearSwap p)
  rw [left_shear_swap_involutive p] at he
  linarith only [he]


theorem left_shear_swap_congruences (p : TypeIILeftPoint) :
    leftPointCongruences (leftShearSwap p) ↔ leftPointCongruences p := by
  unfold leftPointCongruences
  rw [left_shear_swap_bottom,left_shear_swap_key,dvd_neg,dvd_neg]
  change _ ∧ _ ↔ _ ∧ _
  exact and_comm


abbrev UpperPseudoKey := (ℕ × ℕ × ℕ × ℤ) × (Σ _ : ℤ × ℤ, ℕ)


def upperPseudoKey (p : TypeIILeftPoint) : UpperPseudoKey :=
  ((p.level.t,p.level.common,p.level.first,p.relative 0 0),
    ⟨(p.v,p.w), p.level.auxiliary.gcd p.level.second⟩)


theorem left_upper_pseudo_gcd_data (p : TypeIILeftPoint)
    (hN : 0 < p.level.second) (hAux : leftAuxiliaryDivides p.level)
    (hS : 0 < leftLevelScale p.level) (hC : leftPointCongruences p)
    (hc : p.relative 1 0 = 0) (hKey : leftPointKey p ≠ 0) :
    let e := p.level.auxiliary.gcd p.level.second
    let d := p.level.auxiliary / e
    let n := p.level.second / e
    0 < e ∧ 0 < d ∧ 0 < n ∧ d ∣ p.level.common * p.level.first ∧
    p.level.auxiliary = d * e ∧ p.level.second = n * e ∧
    e ∣ (p.w - p.v).natAbs ∧ n ∣ (leftPointKey p).natAbs := by
  intro e d n
  obtain ⟨he,hd,hn,hde,hne,hdiv⟩ := typeII_pseudodiagonal_gcd_split hN hAux.1 hAux.2
  have hES : (e : ℤ) ∣ (leftLevelScale p.level : ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [leftLevelScale]
    exact (Nat.gcd_dvd_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hs : (leftLevelScale p.level : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  have hnD : (p.level.second : ℤ) ∣ leftPointKey p / (leftLevelScale p.level : ℤ) := by
    obtain ⟨k,hk⟩ := hC.2
    rw [Nat.cast_mul] at hk
    rw [hk, mul_assoc, mul_comm (leftLevelScale p.level : ℤ),Int.mul_ediv_cancel _ hs]
    exact dvd_mul_right _ _
  have heD : (e : ℤ) ∣ leftPointKey p / (leftLevelScale p.level : ℤ) :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hnD
  have heShift : e ∣ (p.w - p.v).natAbs := lower_shear_key_reduced_upper hs hES heD hc
  have hnNat : p.level.second ∣ (leftPointKey p).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((dvd_mul_left _ _).trans
      (by simpa only [Nat.cast_mul] using hC.2)))
  refine ⟨he,hd,hn,hdiv,hde,hne,heShift,?_⟩
  exact (dvd_mul_right n e).trans (hne ▸ hnNat)


theorem typeii_left_upper_pseudodiagonal_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V H B : ℕ) {R : ℝ},
      0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧
        p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
        p.level.first ∈ Finset.Icc 1 N₁ ∧ p.level.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧ p.relative 1 0 = 0 ∧
        leftPointKey p ≠ 0 ∧ (leftPointKey p).natAbs ≤ H ∧ p.level.common * p.level.first ≤ H ∧
        (p.relative 0 1).natAbs ≤ B) →
      (∑ p ∈ S, (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹) ≤
      C * (H : ℝ) ^ (2 * ε) * (T * N₀ * N₁ : ℝ) *
        ((L.card : ℝ) * N₂ + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε)) *
        (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  obtain ⟨A,hA,hDiv⟩ := nat_divisor_fiber_bound hε
  obtain ⟨K,hK,hShift⟩ := shift_divisor_indices_card hε
  let C := max (2 * A ^ 2) K
  refine ⟨C,hK.trans_le (le_max_right _ _),fun S L T N₀ N₁ N₂ V H B R hR hL hS => ?_⟩
  let signs : Finset ℤ := {1,-1}
  let Q := (Finset.Icc 1 T ×ˢ Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₁ ×ˢ signs) ×ˢ shiftDivisorIndices L N₂
  let b (p : TypeIILeftPoint) := p.relative 0 1
  let d (p : TypeIILeftPoint) := p.level.auxiliary / p.level.auxiliary.gcd p.level.second
  let n (p : TypeIILeftPoint) := p.level.second / p.level.auxiliary.gcd p.level.second
  have hData (p : TypeIILeftPoint) (hp : p ∈ S) :
      let e := p.level.auxiliary.gcd p.level.second
      0 < e ∧ 0 < d p ∧ 0 < n p ∧ d p ∣ p.level.common * p.level.first ∧
        p.level.auxiliary = d p * e ∧ p.level.second = n p * e ∧
        e ∣ (p.w - p.v).natAbs ∧ n p ∣ (leftPointKey p).natAbs := by
    obtain ⟨_,_,ht,h₀,_,h₂,hAux,hcon,hc,hK,_,_,_⟩ := hS p hp
    have ht' : 0 < p.level.t := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp ht).1; omega)
    have h₀' : 0 < p.level.common := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp h₀).1; omega)
    have h₂' : 0 < p.level.second := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp h₂).1; omega)
    exact left_upper_pseudo_gcd_data p h₂' hAux (by unfold leftLevelScale; have := hAux.1; positivity) hcon hc hK
  have hMap (p : TypeIILeftPoint) (hp : p ∈ S) : upperPseudoKey p ∈ Q := by
    obtain ⟨hv,hw,ht,h₀,h₁,h₂,_,_,hc,_,_,_,_⟩ := hS p hp
    obtain ⟨he,_,_,_,_,_,heShift,_⟩ := hData p hp
    have hsign := (sl2_diagonal_entries_of_triangular p.relative (Or.inr hc)).1
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht,
      Finset.mem_product.mpr ⟨h₀, Finset.mem_product.mpr ⟨h₁,?_⟩⟩⟩, ?_⟩
    · simpa only [upperPseudoKey,signs,Finset.mem_insert,Finset.mem_singleton] using hsign
    · apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨hv,hw⟩, Finset.mem_filter.mpr ⟨?_,heShift⟩⟩
      exact Finset.mem_Icc.mpr ⟨he, (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (by
        have := (Finset.mem_Icc.mp h₂).1
        omega))).trans (Finset.mem_Icc.mp h₂).2⟩
  have hFib (j : ℤ) (_ : j ∈ boundedSignedEntries B) (k : UpperPseudoKey) (_ : k ∈ Q) :
      ((((S.filter fun p => b p = j).filter fun p => upperPseudoKey p = k).card : ℕ) : ℝ) ≤
        (A * (H : ℝ) ^ ε) ^ 2 := by
    let F := (S.filter fun p => b p = j).filter fun p => upperPseudoKey p = k
    let U := (k.1.2.1 * k.1.2.2.1).divisors
    let K₀ := A * (H : ℝ) ^ ε
    have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity
    have hCore (p : TypeIILeftPoint) (hp : p ∈ F) :
        p.level.t = k.1.1 ∧ p.level.common = k.1.2.1 ∧ p.level.first = k.1.2.2.1 ∧
          p.relative 0 0 = k.1.2.2.2 ∧ p.v = k.2.1.1 ∧ p.w = k.2.1.2 ∧
          p.level.auxiliary.gcd p.level.second = k.2.2 := by
      have h := (Finset.mem_filter.mp hp).2
      exact ⟨congrArg (fun u : UpperPseudoKey => u.1.1) h,
        congrArg (fun u : UpperPseudoKey => u.1.2.1) h, congrArg (fun u : UpperPseudoKey => u.1.2.2.1) h,
        congrArg (fun u : UpperPseudoKey => u.1.2.2.2) h, congrArg (fun u : UpperPseudoKey => u.2.1.1) h,
        congrArg (fun u : UpperPseudoKey => u.2.1.2) h, congrArg (fun u : UpperPseudoKey => u.2.2) h⟩
    have hF (p : TypeIILeftPoint) (hp : p ∈ F) : p ∈ S ∧ b p = j :=
      Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hNonzero (p : TypeIILeftPoint) (hp : p ∈ F) : 0 < k.1.2.1 * k.1.2.2.1 := by
      obtain ⟨_,h₀,h₁,_,_,_,_⟩ := hCore p hp
      obtain ⟨_,_,_,hN₀,hN₁,_,_,_,_,_,_,_,_⟩ := hS p (hF p hp).1
      rw [← h₀,← h₁]
      exact Nat.mul_pos (Finset.mem_Icc.mp hN₀).1 (Finset.mem_Icc.mp hN₁).1
    have hMap' (p : TypeIILeftPoint) (hp : p ∈ F) : d p ∈ U := by
      obtain ⟨_,h₀,h₁,_,_,_,_⟩ := hCore p hp
      have hd := (hData p (hF p hp).1).2.2.2.1
      rw [h₀,h₁] at hd
      exact Nat.mem_divisors.mpr ⟨hd,(hNonzero p hp).ne'⟩
    have hU : F.Nonempty → (U.card : ℝ) ≤ K₀ := by
      rintro ⟨p,hp⟩
      obtain ⟨_,h₀,h₁,_,_,_,_⟩ := hCore p hp
      have hH := (hS p (hF p hp).1).2.2.2.2.2.2.2.2.2.2.2.1
      rw [h₀,h₁] at hH
      exact hDiv U id (hNonzero p hp) hH (fun _ hu => (Nat.mem_divisors.mp hu).1) (fun _ _ _ _ h => h)
    have hSub (d₀ : ℕ) : ((F.filter fun p => d p = d₀).card : ℝ) ≤ K₀ := by
      let G := F.filter (fun p => d p = d₀)
      rcases G.eq_empty_or_nonempty with hG | ⟨p,hp⟩
      · change (G.card : ℝ) ≤ _
        rw [hG,Finset.card_empty,Nat.cast_zero]
        exact hK₀
      have hEq (r : TypeIILeftPoint) (hr : r ∈ G) :
          leftLevelScale r.level = d₀ * k.2.2 * k.1.2.1 * k.1.1 ^ 2 ∧
            r.relative = p.relative ∧ r.v = p.v ∧ r.w = p.w := by
        obtain ⟨hrF,hrD⟩ := Finset.mem_filter.mp hr
        obtain ⟨ht,h₀,_,ha,hv,hw,he⟩ := hCore r hrF
        obtain ⟨hpF,_⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,_,_,hpa,hpv,hpw,_⟩ := hCore p hpF
        have hrd := (hData r (hF r hrF).1).2.2.2.2.1
        rw [hrD,he] at hrd
        refine ⟨by rw [leftLevelScale,hrd,h₀,ht],?_,hv.trans hpv.symm,hw.trans hpw.symm⟩
        have hrc := (hS r (hF r hrF).1).2.2.2.2.2.2.2.2.1
        have hpc := (hS p (hF p hpF).1).2.2.2.2.2.2.2.2.1
        have htop := ha.trans hpa.symm
        have hbottom := (sl2_diagonal_entries_of_triangular r.relative (Or.inr hrc)).2.trans
          (htop.trans (sl2_diagonal_entries_of_triangular p.relative (Or.inr hpc)).2.symm)
        apply Subtype.ext
        ext i l
        fin_cases i <;> fin_cases l
        · exact htop
        · exact (hF r hrF).2.trans (hF p hpF).2.symm
        · exact hrc.trans hpc.symm
        · exact hbottom
      have hKey (r : TypeIILeftPoint) (hr : r ∈ G) : leftPointKey r = leftPointKey p := by
        obtain ⟨hScale,hg,hv,hw⟩ := hEq r hr
        unfold leftPointKey
        rw [hScale,hg,hv,hw,← (hEq p hp).1]
      have hpS := (hF p (Finset.mem_filter.mp hp).1).1
      have hNz := (hS p hpS).2.2.2.2.2.2.2.2.2.1
      have hH := (hS p hpS).2.2.2.2.2.2.2.2.2.2.1
      apply hDiv G n (Int.natAbs_pos.mpr hNz) hH
      · intro r hr
        obtain ⟨hrF,_⟩ := Finset.mem_filter.mp hr
        rw [← hKey r hr]
        exact (hData r (hF r hrF).1).2.2.2.2.2.2.2
      · intro r hr u hu hNU
        obtain ⟨hrF,hrD⟩ := Finset.mem_filter.mp hr
        obtain ⟨huF,huD⟩ := Finset.mem_filter.mp hu
        obtain ⟨hrt,hr₀,hr₁,_,_,_,hrE⟩ := hCore r hrF
        obtain ⟨hut,hu₀,hu₁,_,_,_,huE⟩ := hCore u huF
        obtain ⟨_,_,_,_,hrAux,hr₂,_,_⟩ := hData r (hF r hrF).1
        obtain ⟨_,_,_,_,huAux,hu₂,_,_⟩ := hData u (hF u huF).1
        have hAux := hrAux.trans (by rw [hrD,hrE,← huE,← huD,← huAux])
        have hSecond := hr₂.trans (by rw [hNU,hrE,← huE,← hu₂])
        have hT := hrt.trans hut.symm
        have h₀ := hr₀.trans hu₀.symm
        have h₁ := hr₁.trans hu₁.symm
        have hLevel : r.level = u.level := by
          cases hR : r.level with
          | mk rt r₀ r₁ r₂ rd =>
            cases hU : u.level with
            | mk ut u₀ u₁ u₂ ud =>
              rw [hR,hU] at hAux hSecond hT h₀ h₁
              congr
        obtain ⟨_,hrM,hrV,hrW⟩ := hEq r hr
        obtain ⟨_,huM,huV,huW⟩ := hEq u hu
        have hg := hrM.trans huM.symm
        have hv := hrV.trans huV.symm
        have hw := hrW.trans huW.symm
        cases r
        cases u
        congr
    change (F.card : ℝ) ≤ K₀ ^ 2
    rcases F.eq_empty_or_nonempty with hF₀ | hFN
    · rw [hF₀,Finset.card_empty,Nat.cast_zero]
      positivity
    rw [Finset.card_eq_sum_card_fiberwise hMap',Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ U, K₀ := Finset.sum_le_sum fun d _ => hSub d
      _ = (U.card : ℝ) * K₀ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ K₀ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hU hFN) hK₀
  have hIn := sum_upper_entry_of_uniform_fibers S Q b upperPseudoKey B hR (sq_nonneg (A * (H : ℝ) ^ ε))
    (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2.2.2.2) hMap hFib
  have hQ : (Q.card : ℝ) =
      (2 * (T * N₀ * N₁ : ℝ)) * (shiftDivisorIndices L N₂).card := by
    simp only [Q,Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel,
      show signs.card = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hShift' :
      ((shiftDivisorIndices L N₂).card : ℝ) ≤
        (L.card : ℝ) * N₂ + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε) := by
    apply (hShift L V N₂ hL).trans
    gcongr
    exact le_max_right _ _
  rw [hQ] at hIn
  have hCoeff : 2 * (A * (H : ℝ) ^ ε) ^ 2 ≤ C * (H : ℝ) ^ (2 * ε) := by
    rw [mul_pow,mul_comm (2 : ℝ) ε,Real.rpow_mul (Nat.cast_nonneg H),Real.rpow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  refine hIn.trans ?_
  have hLog : 0 ≤ 1 + 2 * R * (1 + Real.log (B : ℝ)) := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simpa only [Nat.cast_zero,Real.log_zero,add_zero,mul_one] using
        (show 0 ≤ 1 + 2 * R by positivity)
    · exact add_nonneg zero_le_one (mul_nonneg (by positivity)
        (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hB))))
  rw [show (A * (H : ℝ) ^ ε) ^ 2 * (2 * (T * N₀ * N₁ : ℝ) * (shiftDivisorIndices L N₂).card) =
    (2 * (A * (H : ℝ) ^ ε) ^ 2) * (T * N₀ * N₁ : ℝ) * (shiftDivisorIndices L N₂).card by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hCoeff (by positivity))
    hShift' (Nat.cast_nonneg _) (by positivity)) hLog


abbrev DoubleDiagonalKey := (ℕ × ℕ × ℕ × ℕ) × ℤ × ℤ


def doubleDiagonalKey (p : TypeIILeftPoint) : DoubleDiagonalKey :=
  ((p.level.t,p.level.common,p.level.first,p.level.second),p.v,p.relative 0 0)


theorem typeii_left_double_diagonal_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ H B : ℕ) {R : ℝ},
      0 < R →
      (∀ p ∈ S, p.v ∈ L ∧ p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
        p.level.first ∈ Finset.Icc 1 N₁ ∧ p.level.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides p.level ∧ p.relative 1 0 = 0 ∧ leftPointKey p = 0 ∧
        p.level.common * p.level.first * p.level.second ≤ H ∧ (p.relative 0 1).natAbs ≤ B) →
      (∑ p ∈ S, (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹) ≤
        C * (H : ℝ) ^ ε * (T * N₀ * N₁ * N₂ : ℝ) * (L.card : ℝ) *
          (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  obtain ⟨A,hA,hDiv⟩ := nat_divisor_fiber_bound hε
  refine ⟨2 * A, by positivity, fun S L T N₀ N₁ N₂ H B R hR hS => ?_⟩
  let signs : Finset ℤ := {1,-1}
  let Q := (Finset.Icc 1 T ×ˢ Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂) ×ˢ L ×ˢ signs
  let b (p : TypeIILeftPoint) := p.relative 0 1
  have hMap (p : TypeIILeftPoint) (hp : p ∈ S) : doubleDiagonalKey p ∈ Q := by
    obtain ⟨hv,ht,h₀,h₁,h₂,_,hc,_,_,_⟩ := hS p hp
    have hDiag := (sl2_diagonal_entries_of_triangular p.relative (Or.inr hc)).1
    exact Finset.mem_product.mpr ⟨(left_level_members_of_box p.level T N₀ N₁ N₂).2 ⟨ht,h₀,h₁,h₂⟩,
      Finset.mem_product.mpr ⟨hv, by simpa only [doubleDiagonalKey,signs,Finset.mem_insert,Finset.mem_singleton] using hDiag⟩⟩
  have hFiber (j : ℤ) (_ : j ∈ boundedSignedEntries B) (k : DoubleDiagonalKey) (_ : k ∈ Q) :
      ((((S.filter fun p => b p = j).filter fun p => doubleDiagonalKey p = k).card : ℕ) : ℝ) ≤
        A * (H : ℝ) ^ ε := by
    let F := (S.filter fun p => b p = j).filter fun p => doubleDiagonalKey p = k
    let P := k.1.2.1 * k.1.2.2.1 * k.1.2.2.2
    rcases F.eq_empty_or_nonempty with hF₀ | ⟨p,hp⟩
    · change (F.card : ℝ) ≤ _
      rw [hF₀,Finset.card_empty,Nat.cast_zero]
      positivity
    have hMain (p : TypeIILeftPoint) (hp : p ∈ F) :
        p ∈ S ∧ p.relative 0 1 = j ∧ p.level.t = k.1.1 ∧ p.level.common = k.1.2.1 ∧
          p.level.first = k.1.2.2.1 ∧ p.level.second = k.1.2.2.2 ∧ p.v = k.2.1 ∧ p.relative 0 0 = k.2.2 := by
      obtain ⟨hpS,hK⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp,bp⟩ := Finset.mem_filter.mp hpS
      exact ⟨hp,bp,congrArg (fun z : DoubleDiagonalKey => z.1.1) hK,
        congrArg (fun z : DoubleDiagonalKey => z.1.2.1) hK,
        congrArg (fun z : DoubleDiagonalKey => z.1.2.2.1) hK,
        congrArg (fun z : DoubleDiagonalKey => z.1.2.2.2) hK,
        congrArg (fun z : DoubleDiagonalKey => z.2.1) hK,congrArg (fun z : DoubleDiagonalKey => z.2.2) hK⟩
    obtain ⟨hpS,_,_,h₀,h₁,h₂,_,_⟩ := hMain p hp
    obtain ⟨_,_,hP₀,hP₁,hP₂,_,_,_,hPoly,_⟩ := hS p hpS
    have hP : 0 < P := by
      unfold P
      rw [← h₀,← h₁,← h₂]
      exact Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hP₀).1 (Finset.mem_Icc.mp hP₁).1)
        (Finset.mem_Icc.mp hP₂).1
    have hPH : P ≤ H := by simpa only [P,← h₀,← h₁,← h₂] using hPoly
    apply hDiv F (fun p => p.level.auxiliary) hP hPH
    · intro r hr
      obtain ⟨hrS,_,_,hr₀,hr₁,hr₂,_,_⟩ := hMain r hr
      simpa only [P,← hr₀,← hr₁,← hr₂] using (hS r hrS).2.2.2.2.2.1.2
    · intro r hr u hu hAux
      change r.level.auxiliary = u.level.auxiliary at hAux
      obtain ⟨hrS,hrb,hrt,hr₀,hr₁,hr₂,hrv,hra⟩ := hMain r hr
      obtain ⟨huS,hub,hut,hu₀,hu₁,hu₂,huv,hua⟩ := hMain u hu
      have hT := hrt.trans hut.symm
      have h₀ := hr₀.trans hu₀.symm
      have h₁ := hr₁.trans hu₁.symm
      have h₂ := hr₂.trans hu₂.symm
      have hLevel : r.level = u.level := by
        cases hR : r.level
        cases hU : u.level
        rw [hR,hU] at hAux hT h₀ h₁ h₂
        congr
      have hv : r.v = u.v := hrv.trans huv.symm
      obtain ⟨_,ht,h₀,_,_,hD,hrc,hrk,_,_⟩ := hS r hrS
      obtain ⟨_,_,_,_,_,_,huc,huk,_,_⟩ := hS u huS
      have hSPos : 0 < leftLevelScale r.level := by
        unfold leftLevelScale
        have := (Finset.mem_Icc.mp ht).1
        have := (Finset.mem_Icc.mp h₀).1
        have := hD.1
        positivity
      have hS' : (leftLevelScale r.level : ℤ) ≠ 0 := by exact_mod_cast hSPos.ne'
      rw [leftPointKey, ← hLevel, ← hv] at huk
      obtain ⟨hw,hg⟩ := lower_shear_key_vanishing_unique hS' hrk huk hrc huc (hrb.trans hub.symm) (hra.trans hua.symm)
      cases r
      cases u
      congr
  have h := sum_upper_entry_of_uniform_fibers S Q b doubleDiagonalKey B hR
    (by positivity : 0 ≤ A * (H : ℝ) ^ ε) (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2)
    hMap hFiber
  convert h using 1
  simp only [Q,Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel,
    show signs.card = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
  ring


def reducedLowerEntry (p : TypeIILeftPoint) : ℤ := p.relative 1 0 / p.level.auxiliary


def levelWithoutAuxiliary (q : TypeIILeftLevel) : ℕ := q.common * q.t ^ 2


theorem left_lower_triangular_reduced_factors (p : TypeIILeftPoint)
    (hA : leftAuxiliaryDivides p.level) (hC : leftPointCongruences p)
    (hb : p.relative 0 1 = 0) (hc : p.relative 1 0 ≠ 0) (hKey : leftPointKey p ≠ 0) :
    let k := reducedLowerEntry p
    let E := (levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - k
    p.relative 1 0 = (p.level.auxiliary : ℤ) * k ∧ k ≠ 0 ∧
      p.level.t ^ 2 * p.level.common * p.level.first ∣ k.natAbs ∧
      leftPointKey p = (p.level.auxiliary : ℤ) * E ∧ E ≠ 0 ∧ p.level.second ∣ E.natAbs := by
  intro k E
  have hA' : (p.level.auxiliary : ℤ) ≠ 0 := by exact_mod_cast hA.1.ne'
  have hs : leftLevelScale p.level = p.level.auxiliary * levelWithoutAuxiliary p.level := by
    unfold leftLevelScale levelWithoutAuxiliary
    ring
  have hDiv : (p.level.auxiliary : ℤ) ∣ p.relative 1 0 := by
    have h := hC.1
    rw [hs, Nat.cast_mul, Nat.cast_mul] at h
    exact (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans h)
  have hEntry := (Int.ediv_mul_cancel hDiv).symm
  rw [mul_comm] at hEntry
  change p.relative 1 0 = (p.level.auxiliary : ℤ) * k at hEntry
  have hk : k ≠ 0 := by
    intro h
    exact hc (by simp [hEntry,h])
  have hLower := hC.1
  rw [hs, Nat.cast_mul,Nat.cast_mul,mul_assoc,hEntry,mul_dvd_mul_iff_left hA'] at hLower
  have hNat : levelWithoutAuxiliary p.level * p.level.first ∣ k.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul]
    exact Int.dvd_natAbs.mpr hLower
  have hE : leftPointKey p = (p.level.auxiliary : ℤ) * E := by
    unfold leftPointKey leftShearKey
    rw [hs, Nat.cast_mul, hb, mul_zero, add_zero, hEntry,
      (sl2_diagonal_entries_of_triangular p.relative (Or.inl hb)).2]
    dsimp only [E]
    ring
  have hEnz : E ≠ 0 := by
    intro h
    exact hKey (by simp [hE,h])
  have hUpper := hC.2
  rw [hE, hs, Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_dvd_mul_iff_left hA'] at hUpper
  refine ⟨hEntry,hk,by simpa only [levelWithoutAuxiliary,mul_comm p.level.common] using hNat,
    hE,hEnz,?_⟩
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((dvd_mul_left _ _).trans hUpper))


theorem left_lower_triangular_reduced_entry_bound (p : TypeIILeftPoint)
    {D R : ℝ} (hD : 0 < D) (hR : 0 < R) (hAux : D ≤ (p.level.auxiliary : ℝ))
    (hEntry : p.relative 1 0 = (p.level.auxiliary : ℤ) * reducedLowerEntry p)
    (hk : reducedLowerEntry p ≠ 0) :
    (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹ ≤
      (D * R)⁻¹ * ((reducedLowerEntry p).natAbs : ℝ)⁻¹ := by
  let k : ℝ := (reducedLowerEntry p).natAbs
  have hk' : 0 < k := by
    dsimp only [k]
    exact_mod_cast Int.natAbs_pos.mpr hk
  have hcd : ((p.relative 1 0).natAbs : ℝ) = (p.level.auxiliary : ℝ) * k := by
    rw [hEntry,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  rw [hcd,← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAux hR.le) hk'.le
  nlinarith only [h]


def lowerFactorTuple (p : TypeIILeftPoint) : SkewLowerFactors :=
  ((p.level.t,p.level.common,p.level.first),p.level.second,p.level.auxiliary)


set_option maxHeartbeats 1900000 in
theorem typeii_left_lower_triangular_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (H : ℕ) {D R : ℝ},
      0 < D → 0 < R →
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧ leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧
        p.relative 0 1 = 0 ∧ p.relative 1 0 ≠ 0 ∧ leftPointKey p ≠ 0 ∧
        D ≤ (p.level.auxiliary : ℝ) ∧ (reducedLowerEntry p).natAbs ≤ H ∧
        ((levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - reducedLowerEntry p).natAbs ≤ H ∧
        0 < p.level.common * p.level.first * p.level.second ∧ p.level.common * p.level.first * p.level.second ≤ H) →
      (∑ p ∈ S, (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹) ≤
        C * (L.card : ℝ) ^ 2 * (D * R)⁻¹ * (H : ℝ) ^ ε * (1 + Real.log (H : ℝ)) := by
  let e := ε / 5
  have he : 0 < e := div_pos hε (by norm_num)
  obtain ⟨A,hA,hCount⟩ := typeII_lower_entry_level_fibers he
  obtain ⟨B,hB,hDiv⟩ := divisor_count_le_rpow he
  refine ⟨4 * A ^ 2 * B ^ 3, by positivity,fun S L H D R hD hR hS => ?_⟩
  let T := (boundedSignedEntries H).filter (· ≠ 0)
  let signs : Finset ℤ := {1,-1}
  let U := L ×ˢ L ×ˢ signs
  let f (p : TypeIILeftPoint) := (p.v,p.w,p.relative 0 0)
  let K := A ^ 2 * B ^ 3 * (H : ℝ) ^ ε
  let W (k : ℤ) := (D * R)⁻¹ * (k.natAbs : ℝ)⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hData (p : TypeIILeftPoint) (hp : p ∈ S) := by
    obtain ⟨_,_,hAux,hcon,hb,hc,hKey,_,_,_,_,_⟩ := hS p hp
    exact left_lower_triangular_reduced_factors p hAux hcon hb hc hKey
  have hMap (p : TypeIILeftPoint) (hp : p ∈ S) : reducedLowerEntry p ∈ T :=
    Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (hS p hp).2.2.2.2.2.2.2.2.1,(hData p hp).2.1⟩
  have hLocal (k : ℤ) (hk : k ∈ T) :
      (((S.filter (fun p => reducedLowerEntry p = k)).card : ℕ) : ℝ) ≤ 2 * (L.card : ℝ) ^ 2 * K := by
    let F := S.filter (fun p => reducedLowerEntry p = k)
    have hk₀ := Int.natAbs_pos.mpr (Finset.mem_filter.mp hk).2
    have hkH := mem_bounded_signed_entries.mp (Finset.mem_filter.mp hk).1
    have hMap' (p : TypeIILeftPoint) (hp : p ∈ F) : f p ∈ U := by
      obtain ⟨hv,hw,_,_,hb,_,_,_,_,_,_,_⟩ := hS p (Finset.mem_filter.mp hp).1
      have hsgn := (sl2_diagonal_entries_of_triangular p.relative (Or.inl hb)).1
      exact Finset.mem_product.mpr ⟨hv,Finset.mem_product.mpr ⟨hw,by
        simpa only [f,signs,Finset.mem_insert,Finset.mem_singleton] using hsgn⟩⟩
    have hSub (z : ℤ × ℤ × ℤ) :
        (((F.filter (fun p => f p = z)).card : ℕ) : ℝ) ≤ K := by
      let G := F.filter (fun p => f p = z)
      let Q := G.image lowerFactorTuple
      have hCore (p : TypeIILeftPoint) (hp : p ∈ G) :
          p ∈ S ∧ reducedLowerEntry p = k ∧ p.v = z.1 ∧ p.w = z.2.1 ∧ p.relative 0 0 = z.2.2 := by
        obtain ⟨hp,hZ⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
        exact ⟨hp,hk,congrArg Prod.fst hZ,congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) hZ,
          congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) hZ⟩
      have hInj : Set.InjOn lowerFactorTuple (G : Set TypeIILeftPoint) := by
        intro p hp r hr hpq
        obtain ⟨hp,hpK,hpv,hpw,hpa⟩ := hCore p hp
        obtain ⟨hr,hrK,hrv,hrw,hra⟩ := hCore r hr
        have hAux : p.level.auxiliary = r.level.auxiliary := congrArg (fun q : SkewLowerFactors => q.2.2) hpq
        have hEntry := (hData p hp).1
        have hEntry' := (hData r hr).1
        rw [hpK,hAux,← hrK,← hEntry'] at hEntry
        have h₁ : p.level.t = r.level.t := congrArg (fun q : SkewLowerFactors => q.1.1) hpq
        have h₂ : p.level.common = r.level.common := congrArg (fun q : SkewLowerFactors => q.1.2.1) hpq
        have h₃ : p.level.first = r.level.first := congrArg (fun q : SkewLowerFactors => q.1.2.2) hpq
        have h₄ : p.level.second = r.level.second := congrArg (fun q : SkewLowerFactors => q.2.1) hpq
        have hLevel : p.level = r.level := by
          cases hP : p.level
          cases hR : r.level
          rw [hP,hR] at h₁ h₂ h₃ h₄ hAux
          congr
        have hUpper₀ : p.relative 0 1 = 0 := (hS p hp).2.2.2.2.1
        have hUpper₁ : r.relative 0 1 = 0 := (hS r hr).2.2.2.2.1
        have ha : p.relative 0 0 = r.relative 0 0 := hpa.trans hra.symm
        have hg : p.relative = r.relative := by
          apply Subtype.ext
          ext a b
          fin_cases a <;> fin_cases b
          · exact ha
          · exact hUpper₀.trans hUpper₁.symm
          · exact hEntry
          · exact (sl2_diagonal_entries_of_triangular p.relative (Or.inl hUpper₀)).2.trans <|
              ha.trans (sl2_diagonal_entries_of_triangular r.relative (Or.inl hUpper₁)).2.symm
        have hv := hpv.trans hrv.symm
        have hw := hpw.trans hrw.symm
        cases p
        cases r
        congr
      let E (q : ℕ × ℕ × ℕ) := ((q.2.1 * q.1 ^ 2 : ℕ) : ℤ) * z.2.2 * (z.2.1 - z.1) - k
      have hQ (q : SkewLowerFactors) (hq : q ∈ Q) :
          skewLowerLevelBase q.1 ∣ k.natAbs ∧ E q.1 ≠ 0 ∧
          q.2.1 ∣ (E q.1).natAbs ∧ (E q.1).natAbs ≤ H ∧
          q.2.2 ∣ q.1.2.1 * q.1.2.2 * q.2.1 ∧ 0 < q.1.2.1 * q.1.2.2 * q.2.1 ∧
          q.1.2.1 * q.1.2.2 * q.2.1 ≤ H := by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hp,hPk,hv,hw,ha⟩ := hCore p hp
        obtain ⟨_,_,hAux,_,_,_,_,_,_,hE,hN₀,hN⟩ := hS p hp
        obtain ⟨_,_,hLow,_,hEnz,hHigh⟩ := hData p hp
        rw [hPk] at hLow
        have hID : E (lowerFactorTuple p).1 =
            (levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - reducedLowerEntry p := by
          simp only [E,lowerFactorTuple,levelWithoutAuxiliary,hPk,hv,hw,ha]
        exact ⟨hLow,hID.symm ▸ hEnz,hID.symm ▸ hHigh,hID.symm ▸ hE,hAux.2,hN₀,hN⟩
      have h := hCount Q hk₀ H H E hQ
      have hD' : (k.natAbs.divisors.card : ℝ) ≤ B * (H : ℝ) ^ e :=
        (hDiv _ hk₀).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkH) he.le) hB.le)
      change (G.card : ℝ) ≤ K
      rw [← Finset.card_image_of_injOn hInj]
      refine h.trans ?_
      calc
        _ ≤ (B * (H : ℝ) ^ e) ^ 3 * (A * (H : ℝ) ^ e) * (A * (H : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hD' _) (by positivity)) (by positivity)
        _ = K := by
          have hr : ((H : ℝ) ^ e) ^ 5 = (H : ℝ) ^ ε := by
            rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
            congr 1
            unfold e
            push_cast
            ring
          unfold K
          rw [← hr]
          ring
    change (F.card : ℝ) ≤ _
    rw [Finset.card_eq_sum_card_fiberwise hMap',Nat.cast_sum]
    refine (Finset.sum_le_sum (fun u _ => hSub u)).trans_eq ?_
    simp only [U,Finset.sum_const,nsmul_eq_mul,Finset.card_product,show signs.card = 2 by decide,
      Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hC (p : TypeIILeftPoint) (hp : p ∈ S) :
    (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹ ≤ W (reducedLowerEntry p) :=
    left_lower_triangular_reduced_entry_bound p hD hR (hS p hp).2.2.2.2.2.2.2.1
      (hData p hp).1 (hData p hp).2.1
  calc
    _ ≤ ∑ p ∈ S, W (reducedLowerEntry p) := Finset.sum_le_sum hC
    _ ≤ ∑ k ∈ T, (2 * (L.card : ℝ) ^ 2 * K) * W k :=
      sum_weights_by_fibers S T reducedLowerEntry W (fun _ => 2 * (L.card : ℝ) ^ 2 * K)
        hMap (fun k _ => by unfold W; positivity) hLocal
    _ = (2 * (L.card : ℝ) ^ 2 * K * (D * R)⁻¹) * ∑ k ∈ T, (k.natAbs : ℝ)⁻¹ := by
      unfold W
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (signed_nonzero_harmonic_le H) (by positivity)).trans_eq
      (by unfold K; ring)


theorem typeii_left_lower_pseudodiagonal_weighted {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V H B : ℕ) {R : ℝ},
      0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, p.v ∈ L ∧ p.w ∈ L ∧
        p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
        p.level.first ∈ Finset.Icc 1 N₁ ∧ p.level.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧ leftPointKey p = 0 ∧
        p.relative 1 0 ≠ 0 ∧ (p.relative 1 0).natAbs ≤ H ∧ p.level.common * p.level.second ≤ H ∧
        (p.relative 0 1).natAbs ≤ B) →
      (∑ p ∈ S, (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹) ≤
      C * (H : ℝ) ^ (2 * ε) * (T * N₀ * N₂ : ℝ) *
        ((L.card : ℝ) * N₁ + (L.card : ℝ) ^ 2 * (C * ((2 * V : ℕ) : ℝ) ^ ε)) *
        (1 + 2 * R * (1 + Real.log (B : ℝ))) := by
  obtain ⟨C,hC,hCount⟩ := typeii_left_upper_pseudodiagonal_weighted hε
  refine ⟨C,hC,fun S L T N₀ N₁ N₂ V H B R hR hL hS => ?_⟩
  let S' := S.image leftShearSwap
  let L' := L.image Neg.neg
  have hCard : L'.card = L.card := Finset.card_image_of_injective _ (neg_injective)
  have hL' : ∀ v ∈ L', Int.natAbs v ≤ V := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    simpa only [Int.natAbs_neg] using hL z hz
  have hData (p : TypeIILeftPoint) (hp : p ∈ S') : p.v ∈ L' ∧ p.w ∈ L' ∧
      p.level.t ∈ Finset.Icc 1 T ∧ p.level.common ∈ Finset.Icc 1 N₀ ∧
      p.level.first ∈ Finset.Icc 1 N₂ ∧ p.level.second ∈ Finset.Icc 1 N₁ ∧
      leftAuxiliaryDivides p.level ∧ leftPointCongruences p ∧ p.relative 1 0 = 0 ∧
      leftPointKey p ≠ 0 ∧ (leftPointKey p).natAbs ≤ H ∧ p.level.common * p.level.first ≤ H ∧
      (p.relative 0 1).natAbs ≤ B := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hv,hw,ht,h₀,h₁,h₂,hAux,hCon,hKey,hc,hcH,hProd,hb⟩ := hS q hq
    have hAux' : leftAuxiliaryDivides (swapLeftLevel q.level) := by
      simpa only [leftAuxiliaryDivides,swapLeftLevel,mul_right_comm q.level.common] using hAux
    rw [left_shear_swap_bottom,left_shear_swap_key,left_shear_swap_upper,neg_eq_zero,neg_ne_zero,
      Int.natAbs_neg,left_shear_swap_congruences]
    exact ⟨Finset.mem_image_of_mem _ hv,Finset.mem_image_of_mem _ hw,ht,h₀,h₂,h₁,
      hAux',hCon,hKey,hc,hcH,hProd,hb⟩
  have h := hCount S' L' T N₀ N₂ N₁ V H B hR hL' hData
  unfold S' at h
  rw [Finset.sum_image (left_shear_swap_involutive.injective.injOn)] at h
  simpa only [left_shear_swap_upper,hCard] using h


theorem left_box_reduced_keys {L : Finset ℤ} {T N₀ N₁ N₂ Z B H : ℕ} {D : ℝ}
    {p : TypeIILeftPoint} (h : TypeIILeftBox L T N₀ N₁ N₂ Z B H D p)
    (hb : p.relative 0 1 = 0) (hc : p.relative 1 0 ≠ 0) (hk : leftPointKey p ≠ 0) :
    (reducedLowerEntry p).natAbs ≤ H ∧
    ((levelWithoutAuxiliary p.level : ℤ) * p.relative 0 0 * (p.w - p.v) - reducedLowerEntry p).natAbs ≤ H := by
  obtain ⟨hEntry,_,_,hKey,_,_⟩ := left_lower_triangular_reduced_factors p h.auxiliary_divides h.congruences hb hc hk
  have hD : 1 ≤ p.level.auxiliary := h.auxiliary_divides.1
  have hLower := h.lower_bounded
  have hUpper := h.key_bounded
  rw [hEntry,Int.natAbs_mul,Int.natAbs_natCast] at hLower
  rw [hKey,Int.natAbs_mul,Int.natAbs_natCast] at hUpper
  exact ⟨(Nat.le_mul_of_pos_left _ hD).trans hLower,(Nat.le_mul_of_pos_left _ hD).trans hUpper⟩


set_option maxHeartbeats 2600000 in
theorem typeii_left_weighted_box_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V Z B H : ℕ)
      {D R : ℝ}, 1 ≤ H → 1 ≤ B → 0 < D → 0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, TypeIILeftBox L T N₀ N₁ N₂ Z B H D p) →
      (∑ p ∈ S, (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹) ≤
        C * (((H : ℝ) ^ (2 * ε)) * (T * N₀ * (L.card : ℝ)) *
          ((N₁ : ℝ) * N₂ + (N₁ + (N₂ : ℝ)) * (L.card : ℝ) * (C * ((2 * V : ℕ) : ℝ) ^ ε)) *
          (1 + 2 * R * (1 + Real.log (B : ℝ))) +
          (L.card : ℝ) ^ 2 * ((D * R)⁻¹ * (H : ℝ) ^ ε * (1 + Real.log (H : ℝ)) +
            ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ (2 * ε))) := by
  obtain ⟨A,hA,hTri⟩ := typeii_left_lower_triangular_weighted hε
  obtain ⟨B₀,hB₀,hOff⟩ := typeii_left_both_nonzero_weighted hε
  obtain ⟨C₁,hC₁,hUp⟩ := typeii_left_upper_pseudodiagonal_weighted hε
  obtain ⟨C₂,hC₂,hLow⟩ := typeii_left_lower_pseudodiagonal_weighted hε
  obtain ⟨C₀,hC₀,hDiag⟩ := typeii_left_double_diagonal_weighted hε
  let K := 1 + A + B₀ + C₁ + C₂ + C₀
  let C' := 5 * K
  let C := 3 * C'
  have hK : 1 ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have hC : K ≤ C := by unfold C C'; linarith only [hK]
  refine ⟨C,le_trans hK hC,fun S L T N₀ N₁ N₂ V Z B H D R hH hB hD hR hL hS => ?_⟩
  let W (p : TypeIILeftPoint) := (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹
  let U (p : TypeIILeftPoint) := (1 + ((p.relative 0 1).natAbs : ℝ) / R)⁻¹
  let V₀ (p : TypeIILeftPoint) := (1 + R * ((p.relative 1 0).natAbs : ℝ))⁻¹
  let J (p : TypeIILeftPoint) := (1 + ((p.relative 0 0).natAbs : ℝ) + ((p.relative 1 1).natAbs : ℝ))⁻¹
  let P := S.filter fun p => p.relative 1 0 = 0
  let Q := S.filter fun p => p.relative 1 0 ≠ 0
  let P₀ := P.filter fun p => leftPointKey p = 0
  let P₁ := P.filter fun p => leftPointKey p ≠ 0
  let Q₀ := Q.filter fun p => leftPointKey p = 0
  let Q₁ := Q.filter fun p => leftPointKey p ≠ 0
  let Q₂ := Q₁.filter fun p => p.relative 0 1 = 0
  let Q₃ := Q₁.filter fun p => p.relative 0 1 ≠ 0
  let G := 1 + 2 * R * (1 + Real.log (B : ℝ))
  let F := (H : ℝ) ^ (2 * ε)
  let K₀ := F * (T * N₀ * (L.card : ℝ)) * ((N₁ : ℝ) * N₂) * G
  let K₁ := F * (T * N₀ * (L.card : ℝ)) * ((L.card : ℝ) * N₁ * (C * ((2 * V : ℕ) : ℝ) ^ ε)) * G
  let K₂ := F * (T * N₀ * (L.card : ℝ)) * ((L.card : ℝ) * N₂ * (C * ((2 * V : ℕ) : ℝ) ^ ε)) * G
  let K₃ := (L.card : ℝ) ^ 2 * ((D * R)⁻¹ * (H : ℝ) ^ ε * (1 + Real.log (H : ℝ)))
  let K₄ := (L.card : ℝ) ^ 2 * (((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ ε * (H : ℝ) ^ (2 * ε))
  have hG : 0 ≤ G := by
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ B by exact_mod_cast hB)
    unfold G
    positivity
  have hF : (H : ℝ) ^ ε ≤ F := by
    unfold F
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH)
    linarith only [hε]
  have hCn (a : ℝ) (haK : a ≤ K) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) :
      5 * (a * v) ≤ C' * w := by
    unfold C'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul haK hvw hv (zero_le_one.trans hK)) (by norm_num)
  have hBox (p : TypeIILeftPoint) (hp : p ∈ S) : 0 < leftLevelScale p.level ∧ 0 < p.level.first ∧
      0 < p.level.common * p.level.first * p.level.second ∧
      p.level.common * p.level.first ≤ H ∧ p.level.common * p.level.second ≤ H := by
    have h := hS p hp
    have ht : 0 < p.level.t := (Finset.mem_Icc.mp h.time_mem).1
    have hn₀ : 0 < p.level.common := (Finset.mem_Icc.mp h.common_mem).1
    have hn₁ : 0 < p.level.first := (Finset.mem_Icc.mp h.first_mem).1
    have hn₂ : 0 < p.level.second := (Finset.mem_Icc.mp h.second_mem).1
    have hAux := h.auxiliary_divides.1
    refine ⟨by unfold leftLevelScale; positivity,hn₁,by positivity,
      (Nat.le_mul_of_pos_right _ hn₂).trans h.level_bounded,?_⟩
    exact (Nat.le_mul_of_pos_right (p.level.common * p.level.second) hn₁).trans
      (by simpa only [mul_right_comm p.level.common] using h.level_bounded)
  have h₀ := hDiag P₀ L T N₀ N₁ N₂ H B hR (fun p hp => by
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.time_mem,h.common_mem,h.first_mem,h.second_mem,h.auxiliary_divides,
      hc,hKey,h.level_bounded,h.upper_bounded⟩)
  have h₁ := hUp P₁ L T N₀ N₁ N₂ V H B hR hL (fun p hp => by
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.right_mem,h.time_mem,h.common_mem,h.first_mem,h.second_mem,
      h.auxiliary_divides,h.congruences,hc,hKey,h.key_bounded,(hBox p hp).2.2.2.1,h.upper_bounded⟩)
  have h₂ := hLow Q₀ L T N₀ N₁ N₂ V H B hR hL (fun p hp => by
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.right_mem,h.time_mem,h.common_mem,h.first_mem,h.second_mem,
      h.auxiliary_divides,h.congruences,hKey,hc,h.lower_bounded,(hBox p hp).2.2.2.2,h.upper_bounded⟩)
  have h₃ := hTri Q₂ L H hD hR (fun p hp => by
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    have hKeys := left_box_reduced_keys h hb hc hKey
    exact ⟨h.left_mem,h.right_mem,h.auxiliary_divides,h.congruences,hb,hc,hKey,h.auxiliary_lower,
      hKeys.1,hKeys.2,(hBox p hp).2.2.1,h.level_bounded⟩)
  have h₄ := hOff Q₃ L H Z (fun p hp => by
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hKey⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have h := hS p hp
    exact ⟨h.left_mem,h.right_mem,(hBox p hp).1,(hBox p hp).2.1,h.congruences,hb,hc,hKey,
      h.lower_bounded,h.key_bounded,h.diagonal_bounded⟩)
  have hSum (E : Finset TypeIILeftPoint) (W' : TypeIILeftPoint → ℝ) {a b : ℝ}
      (hE : ∀ p ∈ E, W p ≤ 5 * W' p)
      (hE' : (∑ p ∈ E, W' p) ≤ a) (hab : 5 * a ≤ b) :
      (∑ p ∈ E, W p) ≤ b := calc
    _ ≤ ∑ p ∈ E, 5 * W' p := Finset.sum_le_sum hE
    _ = 5 * ∑ p ∈ E, W' p := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE' (by norm_num)).trans hab
  have hW₀ (p : TypeIILeftPoint) : W p ≤ 5 * U p := (skew_matrix_envelope_branch hR p.relative).1
  have hW₁ (p : TypeIILeftPoint) : W p ≤ 5 * V₀ p := (skew_matrix_envelope_branch hR p.relative).2.1
  have hW₂ (p : TypeIILeftPoint) : W p ≤ 5 * J p := (skew_matrix_envelope_branch hR p.relative).2.2
  have hC₀K : C₀ ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have hC₁K : C₁ ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have hC₂K : C₂ ≤ K := by unfold K; linarith only [hA,hB₀,hC₁,hC₂,hC₀]
  have h₀' : (∑ p ∈ P₀, W p) ≤ C' * K₀ := by
    refine hSum P₀ U (fun p _ => hW₀ p) h₀ ?_
    have hNon : 0 ≤ (T * N₀ * (L.card : ℝ)) * ((N₁ : ℝ) * N₂) * G := by positivity
    have h := hCn C₀ hC₀K
      (mul_nonneg (show 0 ≤ (H : ℝ) ^ ε by positivity) hNon)
      (mul_le_mul_of_nonneg_right hF hNon)
    unfold K₀
    convert h using 1 <;> unfold G <;> ring
  have hPseudo (a : ℝ) (ha : 0 < a) (haK : a ≤ K) (n n' : ℕ) :
      5 * (a * F * (T * N₀ * n : ℝ) *
          ((L.card : ℝ) * n' + (L.card : ℝ) ^ 2 * (a * ((2 * V : ℕ) : ℝ) ^ ε)) * G) ≤
      C' * (F * (T * N₀ * (L.card : ℝ)) *
        ((n : ℝ) * n' + (L.card : ℝ) * n * (C * ((2 * V : ℕ) : ℝ) ^ ε)) * G) := by
    let X := F * (T * N₀ * n : ℝ)
    let Y := (L.card : ℝ) * n'
    let E := (L.card : ℝ) ^ 2 * ((2 * V : ℕ) : ℝ) ^ ε
    have hE : 0 ≤ E := by unfold E; positivity
    have hYa : Y + E * a ≤ Y + E * C :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (haK.trans hC) hE))
    have hNon : 0 ≤ X * (Y + E * a) * G := by unfold X Y E; positivity
    have hX : 0 ≤ X := by unfold X; positivity
    have hCmp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hYa hX) hG
    have h := hCn a haK hNon hCmp
    convert h using 1 <;> dsimp only [X,Y,E] <;> push_cast <;> ring
  have h₁' : (∑ p ∈ P₁, W p) ≤ C' * (K₀ + K₁) := by
    refine hSum P₁ U (fun p _ => hW₀ p) h₁ ?_
    exact (hPseudo C₁ hC₁ hC₁K N₁ N₂).trans_eq (by unfold K₀ K₁; ring)
  have h₂' : (∑ p ∈ Q₀, W p) ≤ C' * (K₀ + K₂) := by
    refine hSum Q₀ U (fun p _ => hW₀ p) h₂ ?_
    exact (hPseudo C₂ hC₂ hC₂K N₂ N₁).trans_eq (by unfold K₀ K₂; ring)
  have h₃' : (∑ p ∈ Q₂, W p) ≤ C' * K₃ := by
    refine hSum Q₂ V₀ (fun p _ => hW₁ p) h₃ ?_
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH)
    have h := hCn A (show A ≤ K by unfold K; linarith only [hB₀,hC₁,hC₂,hC₀])
      (show 0 ≤ K₃ by unfold K₃; positivity) (le_refl K₃)
    convert h using 1 <;> unfold K₃ <;> ring
  have h₄' : (∑ p ∈ Q₃, W p) ≤ C' * K₄ := by
    refine hSum Q₃ J (fun p _ => hW₂ p) h₄ ?_
    have h := hCn B₀ (show B₀ ≤ K by unfold K; linarith only [hA,hC₁,hC₂,hC₀])
      (show 0 ≤ K₄ by unfold K₄; positivity) (le_refl K₄)
    convert h using 1 <;> unfold K₄ <;> ring
  have e₀ := Finset.sum_filter_add_sum_filter_not S (fun p => p.relative 1 0 = 0) W
  have e₁ := Finset.sum_filter_add_sum_filter_not P (fun p => leftPointKey p = 0) W
  have e₂ := Finset.sum_filter_add_sum_filter_not Q (fun p => leftPointKey p = 0) W
  have e₃ := Finset.sum_filter_add_sum_filter_not Q₁ (fun p => p.relative 0 1 = 0) W
  change (∑ p ∈ P, W p) + (∑ p ∈ Q, W p) = _ at e₀
  change (∑ p ∈ P₀, W p) + (∑ p ∈ P₁, W p) = _ at e₁
  change (∑ p ∈ Q₀, W p) + (∑ p ∈ Q₁, W p) = _ at e₂
  change (∑ p ∈ Q₂, W p) + (∑ p ∈ Q₃, W p) = _ at e₃
  change (∑ p ∈ S, W p) ≤ _
  rw [← e₀,← e₁,← e₂,← e₃]
  refine (add_le_add (add_le_add h₀' h₁') (add_le_add h₂' (add_le_add h₃' h₄'))).trans ?_
  have hRest : 0 ≤ K₁ + K₂ + K₃ + K₄ := by
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH)
    unfold K₁ K₂ K₃ K₄ F
    positivity
  have hC₀' : C' ≤ C := by unfold C C'; linarith only [hK]
  have h := mul_le_mul_of_nonneg_right hC₀' hRest
  calc
    _ = C * K₀ + C' * (K₁ + K₂ + K₃ + K₄) := by unfold C; ring
    _ ≤ C * (K₀ + K₁ + K₂ + K₃ + K₄) := by linarith only [h]
    _ = _ := by unfold K₀ K₁ K₂ K₃ K₄ F G; ring


theorem left_skew_height_comparable {r s A : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hA : 1 ≤ A) (hrs : r ≤ A * s) (hsr : s ≤ A * r)
    (g : SL2Z) :
    1 + skewedMatrixHeight r g ≤ A ^ 2 * (1 + skewedMatrixHeight s g) := by
  let a : ℝ := (g 0 0 : ℤ)
  let b : ℝ := (g 0 1 : ℤ)
  let c : ℝ := (g 1 0 : ℤ)
  let d : ℝ := (g 1 1 : ℤ)
  have hA₀ := zero_lt_one.trans_le hA
  have hab : |b / r| ≤ A * |b / s| := by
    rw [abs_div,abs_div,abs_of_pos hr,abs_of_pos hs]
    calc
      |b| / r ≤ |b| * (A / s) := by
        have h : r⁻¹ ≤ A / s := (le_div_iff₀ hs).mpr (by
          rw [inv_mul_eq_div]; exact (div_le_iff₀ hr).mpr hsr)
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (abs_nonneg b)
      _ = _ := by ring
  have hbc : |r * c| ≤ A * |s * c| := by
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrs (abs_nonneg c)
  have hb := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) hbc 2
  rw [mul_pow,sq_abs,sq_abs] at hb hc
  have hA₂ := one_le_pow₀ hA (n := 2)
  have h₀ := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ a ^ 2 + d ^ 2 + 2 by positivity)
  change 1 + (a ^ 2 + (b / r) ^ 2 + (r * c) ^ 2 + d ^ 2 - 2) / 4 ≤
    A ^ 2 * (1 + (a ^ 2 + (b / s) ^ 2 + (s * c) ^ 2 + d ^ 2 - 2) / 4)
  linarith only [hb,hc,h₀]


theorem left_skew_envelope_comparable {r s A : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hA : 1 ≤ A) (hrs : r ≤ A * s) (hsr : s ≤ A * r)
    (g : SL2Z) :
    (Real.sqrt (1 + skewedMatrixHeight s g))⁻¹ ≤ A * (Real.sqrt (1 + skewedMatrixHeight r g))⁻¹ := by
  have hC := Real.sqrt_le_sqrt (left_skew_height_comparable hr hs hA hrs hsr g)
  have hA₀ := zero_lt_one.trans_le hA
  rw [Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA₀.le] at hC
  have hPos (t : ℝ) : 0 < 1 + skewedMatrixHeight t g := by
    unfold skewedMatrixHeight
    linarith only [sq_nonneg (((g 0 0 : ℤ) : ℝ)),sq_nonneg (((g 0 1 : ℤ) : ℝ) / t),
      sq_nonneg (t * ((g 1 0 : ℤ) : ℝ)),sq_nonneg (((g 1 1 : ℤ) : ℝ))]
  rw [← one_div,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (hPos s)) (Real.sqrt_pos.mpr (hPos r))).mpr
    (by simpa only [one_mul] using hC)


theorem left_reference_polynomial_factors {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    let e := ε / (8 * A)
    0 < e ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (H B V Z : ℕ),
      1 ≤ H → 1 ≤ B → (H : ℝ) ≤ x ^ A → (B : ℝ) ≤ x ^ A → (V : ℝ) ≤ x ^ A → (Z : ℝ) ≤ x ^ A →
      let K := 2 ^ e * (1 + 4 * A / ε)
      (H : ℝ) ^ (2 * e) * (1 + Real.log (B : ℝ)) ≤ K * x ^ ε ∧
      (H : ℝ) ^ (2 * e) * ((2 * V : ℕ) : ℝ) ^ e * (1 + Real.log (B : ℝ)) ≤ K * x ^ ε ∧
      (H : ℝ) ^ e * (1 + Real.log (H : ℝ)) ≤ K * x ^ ε ∧
      ((Z : ℝ) ^ 2 + 1) ^ e * (H : ℝ) ^ (2 * e) ≤ K * x ^ ε := by
  intro e
  have hA₀ := zero_lt_one.trans_le hA
  have he : 0 < e := div_pos hε (by positivity)
  refine ⟨he,?_⟩
  intro x hx H B V Z hH hB hHx hBx hVx hZx K
  have hx₀ := zero_lt_one.trans_le hx
  have hEq : A * e = ε / 8 := by unfold e; field_simp [hA₀.ne']
  have hHalf : 0 < ε / 4 := by positivity
  have hLog (n : ℕ) (hn : 1 ≤ n) (hn' : (n : ℝ) ≤ x ^ A) :
      1 + Real.log (n : ℝ) ≤ (1 + 4 * A / ε) * x ^ (ε / 4) := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
    have h := Real.log_le_log hn₀ hn'
    rw [Real.log_rpow hx₀] at h
    have hxL := Real.log_le_rpow_div hx₀.le hHalf
    have hxP := Real.one_le_rpow hx hHalf.le
    have hC := mul_le_mul_of_nonneg_left hxL hA₀.le
    have hE : A * (x ^ (ε / 4) / (ε / 4)) = (4 * A / ε) * x ^ (ε / 4) := by
      field_simp [hε.ne'] <;> ring
    rw [hE] at hC
    nlinarith only [h,hC,hxP]
  have hH₁ : (H : ℝ) ^ e ≤ x ^ (ε / 8) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg H) hHx he.le
    rwa [← Real.rpow_mul hx₀.le,hEq] at h
  have hH₂ : (H : ℝ) ^ (2 * e) ≤ x ^ (ε / 4) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg H) hHx (by positivity : 0 ≤ 2 * e)
    rwa [← Real.rpow_mul hx₀.le,show A * (2 * e) = ε / 4 by linarith only [hEq]] at h
  have hV : ((2 * V : ℕ) : ℝ) ^ e ≤ 2 ^ e * x ^ (ε / 8) := calc
    _ ≤ (2 * x ^ A) ^ e := by
      apply Real.rpow_le_rpow (by positivity) _ he.le
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hVx (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx₀.le,hEq]
  have hZ : ((Z : ℝ) ^ 2 + 1) ^ e ≤ 2 ^ e * x ^ (ε / 4) := calc
    _ ≤ (2 * x ^ (2 * A)) ^ e := by
      apply Real.rpow_le_rpow (by positivity) _ he.le
      have h := pow_le_pow_left₀ (Nat.cast_nonneg Z) hZx 2
      rw [← Real.rpow_mul_natCast hx₀.le,show A * (2 : ℕ) = 2 * A by push_cast; ring] at h
      have h₁ := Real.one_le_rpow hx (show 0 ≤ 2 * A by positivity)
      linarith only [h,h₁]
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hx₀.le,
      show 2 * A * e = ε / 4 by linarith only [hEq]]
  have hB₀ : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hH₀ : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hTwo : 1 ≤ (2 : ℝ) ^ e := Real.one_le_rpow (by norm_num) he.le
  have hK₀ : 1 ≤ 1 + 4 * A / ε := by linarith only [show 0 ≤ 4 * A / ε by positivity]
  have hFinal {t C : ℝ} (ht : t ≤ ε) (hC₀ : 0 ≤ C) (hC : C ≤ K) : C * x ^ t ≤ K * x ^ ε :=
    mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hx ht) (Real.rpow_nonneg hx₀.le _) (hC₀.trans hC)
  have hKt : 1 + 4 * A / ε ≤ K := by unfold K; exact le_mul_of_one_le_left (by positivity) hTwo
  have hKu : (2 : ℝ) ^ e ≤ K := by unfold K; exact le_mul_of_one_le_right (by positivity) hK₀
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ x ^ (ε / 4) * ((1 + 4 * A / ε) * x ^ (ε / 4)) :=
        mul_le_mul hH₂ (hLog B hB hBx) (by positivity) (by positivity)
      _ = (1 + 4 * A / ε) * x ^ (ε / 2) := by
        rw [show ε / 2 = ε / 4 + ε / 4 by ring,Real.rpow_add hx₀]
        ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by positivity) hKt
  · calc
      _ ≤ x ^ (ε / 4) * (2 ^ e * x ^ (ε / 8)) * ((1 + 4 * A / ε) * x ^ (ε / 4)) :=
        mul_le_mul (mul_le_mul hH₂ hV (by positivity) (by positivity)) (hLog B hB hBx)
          (by positivity) (by positivity)
      _ = K * x ^ (5 * ε / 8) := by
        unfold K
        rw [show 5 * ε / 8 = ε / 4 + ε / 8 + ε / 4 by ring, Real.rpow_add hx₀,Real.rpow_add hx₀]
        ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by unfold K; positivity) le_rfl
  · calc
      _ ≤ x ^ (ε / 8) * ((1 + 4 * A / ε) * x ^ (ε / 4)) :=
        mul_le_mul hH₁ (hLog H hH hHx) (by positivity) (by positivity)
      _ = (1 + 4 * A / ε) * x ^ (3 * ε / 8) := by
        rw [show 3 * ε / 8 = ε / 8 + ε / 4 by ring, Real.rpow_add hx₀]
        ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by positivity) hKt
  · calc
      _ ≤ (2 ^ e * x ^ (ε / 4)) * x ^ (ε / 4) := mul_le_mul hZ hH₂ (by positivity) (by positivity)
      _ = 2 ^ e * x ^ (ε / 2) := by rw [mul_assoc, ← Real.rpow_add hx₀]; congr 1 <;> ring
      _ ≤ _ := hFinal (by linarith only [hε]) (by positivity) hKu


set_option maxHeartbeats 2200000 in
theorem typeii_left_weighted_power_box {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ), 1 ≤ x →
      ∀ (S : Finset TypeIILeftPoint) (L : Finset ℤ) (T N₀ N₁ N₂ V Z B H : ℕ) {D R : ℝ},
      1 ≤ H → 1 ≤ B → (H : ℝ) ≤ x ^ A → (B : ℝ) ≤ x ^ A → (V : ℝ) ≤ x ^ A → (Z : ℝ) ≤ x ^ A →
      0 < D → 0 < R → (∀ v ∈ L, v.natAbs ≤ V) →
      (∀ p ∈ S, TypeIILeftBox L T N₀ N₁ N₂ Z B H D p) →
      (∑ p ∈ S, (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹) ≤
        K * x ^ ε * ((T * N₀ * (L.card : ℝ)) * (1 + R) *
          ((N₁ : ℝ) * N₂ + (N₁ + (N₂ : ℝ)) * (L.card : ℝ)) +
          (L.card : ℝ) ^ 2 * ((D * R)⁻¹ + (Z : ℝ) + 1)) := by
  let e := ε / (8 * A)
  obtain ⟨he,hPower⟩ := left_reference_polynomial_factors hε hA
  obtain ⟨C,hC,hCount⟩ := typeii_left_weighted_box_count he
  let K₀ : ℝ := 2 ^ e * (1 + 4 * A / ε)
  have hK : 0 < K₀ := by unfold K₀; positivity
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨2 * C ^ 2 * K₀,by positivity,?_⟩
  intro x hx S L T N₀ N₁ N₂ V Z B H D R hH hB hHx hBx hVx hZx hD hR hL hS
  have h := hCount S L T N₀ N₁ N₂ V Z B H hH hB hD hR hL hS
  obtain ⟨hF,hFV,hTail,hRad⟩ := hPower x hx H B V Z hH hB hHx hBx hVx hZx
  let F := (H : ℝ) ^ (2 * e)
  let G := 1 + 2 * R * (1 + Real.log (B : ℝ))
  let J := (L.card : ℝ)
  let J₀ := T * N₀ * J
  let P := (N₁ : ℝ) * N₂
  let Q := (N₁ + (N₂ : ℝ)) * J
  let X := K₀ * x ^ ε
  let Y := ((2 * V : ℕ) : ℝ) ^ e
  have hLog := Real.log_nonneg (show (1 : ℝ) ≤ B by exact_mod_cast hB)
  have hF₀ : 0 ≤ F := by unfold F; positivity
  have hG₀ : 0 ≤ G := by unfold G; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hJ : 0 ≤ J₀ := by unfold J₀ J; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q J; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hG : G ≤ 2 * (1 + R) * (1 + Real.log (B : ℝ)) := by unfold G; linarith only [hLog]
  have hB₁ : F * G ≤ 2 * (1 + R) * X := calc
    _ ≤ F * (2 * (1 + R) * (1 + Real.log (B : ℝ))) := mul_le_mul_of_nonneg_left hG hF₀
    _ = 2 * (1 + R) * (F * (1 + Real.log (B : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)
  have hB₂ : F * Y * G ≤ 2 * (1 + R) * X := calc
    _ ≤ F * Y * (2 * (1 + R) * (1 + Real.log (B : ℝ))) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = 2 * (1 + R) * (F * Y * (1 + Real.log (B : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFV (by positivity)
  have hMain : F * J₀ * (P + Q * (C * Y)) * G ≤ 2 * C * X * (J₀ * (1 + R) * (P + Q)) := by
    have hPX : F * G ≤ 2 * C * (1 + R) * X := hB₁.trans (by
      have hG' := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2 * (1 + R) * X by positivity)
      nlinarith only [hG'])
    have hP' := mul_le_mul_of_nonneg_right hPX (mul_nonneg hJ hP)
    have hQ' := mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ J₀ * Q * C by positivity)
    linarith only [hP',hQ']
  have hT : (D * R)⁻¹ * (H : ℝ) ^ e * (1 + Real.log (H : ℝ)) +
      ((Z : ℝ) + 1) * ((Z : ℝ) ^ 2 + 1) ^ e * (H : ℝ) ^ (2 * e) ≤
      X * ((D * R)⁻¹ + (Z : ℝ) + 1) := by
    have hD' := mul_le_mul_of_nonneg_left hTail (show 0 ≤ (D * R)⁻¹ by positivity)
    have hZ' := mul_le_mul_of_nonneg_left hRad (show 0 ≤ (Z : ℝ) + 1 by positivity)
    linarith only [hD',hZ']
  have hT' := mul_le_mul_of_nonneg_left hT (sq_nonneg J)
  have hX' : X ≤ 2 * C * X := by
    have := mul_le_mul_of_nonneg_right hC hX
    linarith only [this,hX]
  have hZT := mul_le_mul_of_nonneg_right hX' (show 0 ≤ J ^ 2 * ((D * R)⁻¹ + (Z : ℝ) + 1) by positivity)
  have hT'' : J ^ 2 * (X * ((D * R)⁻¹ + (Z : ℝ) + 1)) ≤
      2 * C * X * (J ^ 2 * ((D * R)⁻¹ + (Z : ℝ) + 1)) :=
    (le_of_eq (by ring)).trans hZT
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left
    (add_le_add hMain (hT'.trans hT'')) hC₀.le
  convert h' using 1 <;> dsimp only [X,F,J₀,J,P,Q,G,Y] <;> ring


theorem typeii_left_point_relative_matrix {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {q : ℕ} (γ : CongruenceSubgroup.Gamma0 q) (u v : ℤ) :
    (typeIIFourierLeftFrame M R hM hR u)⁻¹ * gamma0RealMatrix q γ * typeIIFourierLeftFrame M R hM hR v =
      (diagonalSkewFrame (M / R) (div_pos hM hR))⁻¹ *
        realHeegnerMatrix (lowerTranslation u * γ.val * (lowerTranslation v)⁻¹) *
          diagonalSkewFrame (M / R) (div_pos hM hR) := by
  simp only [typeIIFourierLeftFrame,lpf_inverse_mul, inv_inv, gamma0RealMatrix,
    MonoidHom.comp_apply, Subgroup.subtype_apply,realHeegnerMatrix,map_mul,map_inv]
  group


theorem left_relative_congruence_support {s n₁ n₂ : ℕ} (hs : 0 < s)
    (hcop : IsCoprime (n₁ : ℤ) (n₂ : ℤ)) (r v w : ℤ) (hr : (n₂ : ℤ) ∣ (n₁ : ℤ) * r - 1)
    (γ : CongruenceSubgroup.Gamma0 (s * n₁ * n₂)) :
    let u (z : ℤ) := (s : ℤ) * n₁ * z * r
    let g := lowerTranslation (u w) * γ.val * (lowerTranslation (u v))⁻¹
    ((s * n₁ : ℕ) : ℤ) ∣ g 1 0 ∧ ((s * n₂ : ℕ) : ℤ) ∣ leftShearKey s v w g := by
  intro u g
  have hT (x y : ℤ) : lowerTranslation x * lowerTranslation y = lowerTranslation (x + y) := by
    apply Subtype.ext
    ext i j
    change ((lowerTranslation x).val * (lowerTranslation y).val) i j = (lowerTranslation (x + y)).val i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h0 : lowerTranslation 0 = (1 : SL2Z) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerTranslation]
  have hA : lowerTranslation (-(u w)) * g * lowerTranslation (u v) = γ.val := by
    unfold g
    rw [show lowerTranslation (-(u w)) * (lowerTranslation (u w) * γ.val * (lowerTranslation (u v))⁻¹) *
      lowerTranslation (u v) = (lowerTranslation (-(u w)) * lowerTranslation (u w)) *
        γ.val * ((lowerTranslation (u v))⁻¹ * lowerTranslation (u v)) by simp only [mul_assoc]]
    rw [hT,neg_add_cancel,h0,inv_mul_cancel,one_mul,mul_one]
  have hΓ : lowerTranslation (-(u w)) * g * lowerTranslation (u v) ∈ CongruenceSubgroup.Gamma0 (s * n₁ * n₂) :=
    hA.symm ▸ γ.property
  obtain ⟨c,hc,h₁,h₂⟩ := (typeII_lower_shear_level_iff hs hcop r v w hr g).mp hΓ
  have h₀ : (s : ℤ) ∣ g 1 0 := ⟨c,hc⟩
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨?_,lower_shear_key_divisor hs h₀ ?_⟩
  · rw [Nat.cast_mul,hc]
    exact mul_dvd_mul_left _ h₁
  · rw [hc,mul_comm (s : ℤ),Int.mul_ediv_cancel _ hs']
    exact h₂


theorem left_relative_matrix_injective (q : ℕ) (u v : ℤ) :
    Function.Injective (fun γ : CongruenceSubgroup.Gamma0 q =>
      lowerTranslation u * γ.val * (lowerTranslation v)⁻¹) := by
  intro γ δ h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h))


def leftReferenceLevel (q : TypeIILeftLevel) : ℕ :=
  leftLevelScale q * q.first * q.second


def leftReferenceShift (q : TypeIILeftLevel) (inverse v : ℤ) : ℤ :=
  (leftLevelScale q : ℤ) * q.first * v * inverse


def leftReferenceRelative (q : TypeIILeftLevel) (inverse : ℤ) (vw : ℤ × ℤ)
    (γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) : SL2Z :=
  lowerTranslation (leftReferenceShift q inverse vw.2) * γ.val *
    (lowerTranslation (leftReferenceShift q inverse vw.1))⁻¹


theorem left_reference_relative_injective (q : TypeIILeftLevel) (inverse : ℤ) (vw : ℤ × ℤ) :
    Function.Injective (leftReferenceRelative q inverse vw) :=
  left_relative_matrix_injective _ _ _


theorem left_reference_support_finite (q : TypeIILeftLevel) (u : ℤ)
    (vw : ℤ × ℤ) {R : ℝ} (hR : 0 < R) {D : ℕ} (hD : 1 ≤ D) :
    {γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q) |
      skewedMatrixHeight R (leftReferenceRelative q u vw γ) ≤ (D : ℝ) ^ 2}.Finite := by
  have hFinite := (signed_sl2_coordinate_box_finite (6 * D) ⌊3 * R * (D : ℝ)⌋₊ ⌊3 * (D : ℝ) / R⌋₊).preimage
    (left_reference_relative_injective q u vw).injOn
  exact hFinite.subset (fun γ hγ => mem_signed_sl2_coordinate_box_of_radius hD hR hγ)


def leftReferenceLongScale (M : ℝ) (q : TypeIILeftLevel) : ℝ :=
  M / (max 1 (q.auxiliary * q.t) : ℕ)


theorem left_reference_long_scale_pos {M : ℝ} (hM : 0 < M) (q : TypeIILeftLevel) :
    0 < leftReferenceLongScale M q := by
  have h : 0 < max 1 (q.auxiliary * q.t) := zero_lt_one.trans_le (le_max_left _ _)
  unfold leftReferenceLongScale
  positivity


theorem left_reference_long_scale_eq (M : ℝ) (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hd : 0 < q.auxiliary) :
    leftReferenceLongScale M q = M / ((q.auxiliary : ℝ) * q.t) := by
  have h : 1 ≤ q.auxiliary * q.t := Nat.mul_pos hd ht
  rw [leftReferenceLongScale, max_eq_right h, Nat.cast_mul]


def leftReferenceRadius (M U : ℝ) (q : TypeIILeftLevel) : ℝ :=
  leftReferenceLongScale M q / U


theorem left_reference_radius_pos {M U : ℝ} (hM : 0 < M) (hU : 0 < U) (q : TypeIILeftLevel) :
    0 < leftReferenceRadius M U q :=
  div_pos (left_reference_long_scale_pos hM q) hU


set_option maxHeartbeats 2100000 in
theorem left_reference_energies_finite {M U Z : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (hZ : 1 ≤ Z)
    (A : Finset TypeIILeftLevel) (L : TypeIILeftLevel → Finset ℤ) (u : TypeIILeftLevel → ℤ)
    (hS : ∀ q ∈ A, 0 < leftLevelScale q ∧ IsCoprime (q.first : ℤ) (q.second : ℤ) ∧
      (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1) :
    let W (p : TypeIILeftPoint) :=
      let r := leftReferenceRadius M U p.level
      let D := diagonalSkewFrame r (left_reference_radius_pos hM (zero_lt_one.trans_le hU) p.level)
      dyadicReferenceSmoothEnvelope Z (D⁻¹ * realHeegnerMatrix p.relative * D)
    ∃ S : Finset TypeIILeftPoint,
      (∀ p ∈ S, p.level ∈ A ∧ p.v ∈ L p.level ∧ p.w ∈ L p.level ∧ leftPointCongruences p ∧
        skewedMatrixHeight (leftReferenceRadius M U p.level) p.relative ≤ (⌊40 * Z⌋₊ : ℝ) ^ 2) ∧
      (∑ q ∈ A, finitePointReferenceEnergy (leftReferenceLevel q) Z (L q)
        (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
          (left_reference_long_scale_pos hM q) (zero_lt_one.trans_le hU)
          (leftReferenceShift q (u q) v)) (fun _ => 1)) = ∑ p ∈ S, W p := by
  intro W
  let E := ⌊40 * Z⌋₊
  have hE₀ : 1 ≤ E := Nat.le_floor (by change (1 : ℝ) ≤ 40 * Z; linarith only [hZ])
  have hE₁ : 39 * Z ≤ (E : ℝ) := by
    have h := Nat.lt_floor_add_one (40 * Z)
    change 40 * Z < (E : ℝ) + 1 at h
    linarith only [h,hZ]
  have hE₂ : 1440 * Z ^ 2 ≤ (E : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 39 * Z by positivity) hE₁ 2
    nlinarith only [h,sq_nonneg Z]
  let R (q : TypeIILeftLevel) := leftReferenceRadius M U q
  have hR (q : TypeIILeftLevel) : 0 < R q :=
    left_reference_radius_pos hM (zero_lt_one.trans_le hU) q
  let C (q : TypeIILeftLevel) (vw : ℤ × ℤ) :
      Finset (CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) :=
    (left_reference_support_finite q (u q) vw (hR q) hE₀).toFinset
  let F := A.sigma fun q => (L q ×ˢ L q).sigma fun vw => C q vw
  let p (t : (Σ q : TypeIILeftLevel, Σ vw : ℤ × ℤ, CongruenceSubgroup.Gamma0 (leftReferenceLevel q))) :
      TypeIILeftPoint :=
    ⟨t.1, t.2.1.1, t.2.1.2, leftReferenceRelative t.1 (u t.1) t.2.1 t.2.2⟩
  let S := F.image p
  have hInj : Function.Injective p := by
    rintro ⟨q,vw,γ⟩ ⟨q',vw',γ'⟩ h
    have hq : q = q' := congrArg TypeIILeftPoint.level h
    subst q'
    have hShift : vw = vw' := Prod.ext (congrArg TypeIILeftPoint.v h) (congrArg TypeIILeftPoint.w h)
    subst vw'
    have hγ : γ = γ' := left_reference_relative_injective q (u q) vw (congrArg TypeIILeftPoint.relative h)
    subst γ'
    rfl
  refine ⟨S,?_,?_⟩
  · intro a ha
    obtain ⟨⟨q,vw,γ⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hq,ht₁⟩ := Finset.mem_sigma.mp ht
    obtain ⟨hvw,hγ⟩ := Finset.mem_sigma.mp ht₁
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    have hRad := (left_reference_support_finite q (u q) vw (hR q) hE₀).mem_toFinset.mp hγ
    obtain ⟨h₀, h₁, h₂⟩ := hS q hq
    exact ⟨hq,hv,hw,left_relative_congruence_support h₀ h₁ (u q) vw.1 vw.2 h₂ γ,hRad⟩
  · unfold S
    rw [Finset.sum_image hInj.injOn]
    simp only [F,Finset.sum_sigma,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q hq
    unfold finitePointReferenceEnergy
    simp only [norm_one,one_mul,periodized_reference_envelope_eq_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro w hw
    let G (γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) := W (p ⟨q,⟨(v,w),γ⟩⟩)
    have hG (γ : CongruenceSubgroup.Gamma0 (leftReferenceLevel q)) (hγ : γ ∉ C q (v,w)) : G γ = 0 := by
      dsimp only [G,W,p]
      apply dyadic_smooth_envelope_zero_of_large hZ
      rw [frame_radial_real_skew]
      have h : ¬ skewedMatrixHeight (R q) (leftReferenceRelative q (u q) (v,w) γ) ≤ (E : ℝ) ^ 2 :=
        fun h => hγ ((left_reference_support_finite q (u q) (v,w) (hR q) hE₀).mem_toFinset.mpr h)
      exact hE₂.trans (lt_of_not_ge h).le
    have hF : (∑' γ, G γ) = ∑ γ ∈ C q (v,w), G γ :=
      tsum_eq_sum (L := SummationFilter.unconditional _) hG
    rw [← hF]
    apply tsum_congr
    intro γ
    dsimp only [G,W,p]
    rw [typeii_left_point_relative_matrix] <;> rfl


theorem left_shear_key_nat_abs_bound {s Z B C V : ℕ} {v w : ℤ} {g : SL2Z}
    (hDiag : (g 0 0).natAbs + (g 1 1).natAbs ≤ Z) (hUpper : (g 0 1).natAbs ≤ B)
    (hLower : (g 1 0).natAbs ≤ C) (hv : v.natAbs ≤ V) (hw : w.natAbs ≤ V) :
    (leftShearKey s v w g).natAbs ≤ s * V * Z + C + s ^ 2 * V ^ 2 * B := by
  have hS₁ := Nat.mul_le_mul_right (g 0 0).natAbs (Nat.mul_le_mul_left s hw)
  have hS₂ := Nat.mul_le_mul_right (g 1 1).natAbs (Nat.mul_le_mul_left s hv)
  have hDiag' := Nat.mul_le_mul_left (s * V) hDiag
  have hU := Nat.mul_le_mul (Nat.mul_le_mul_left (s ^ 2) (Nat.mul_le_mul hv hw)) hUpper
  calc
    _ ≤ (((s : ℤ) * w * g 0 0 - (s : ℤ) * v * g 1 1 - g 1 0).natAbs) +
        (((s : ℤ) ^ 2 * v * w * g 0 1).natAbs) := Int.natAbs_add_le _ _
    _ ≤ (((s : ℤ) * w * g 0 0 - (s : ℤ) * v * g 1 1).natAbs) + (g 1 0).natAbs +
        (((s : ℤ) ^ 2 * v * w * g 0 1).natAbs) :=
      Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
    _ ≤ (s * w.natAbs * (g 0 0).natAbs + s * v.natAbs * (g 1 1).natAbs) + (g 1 0).natAbs +
        s ^ 2 * (v.natAbs * w.natAbs) * (g 0 1).natAbs := by
      simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
      have h := Int.natAbs_sub_le ((s : ℤ) * w * g 0 0) ((s : ℤ) * v * g 1 1)
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
      have h' := Nat.add_le_add_right (Nat.add_le_add_right h (g 1 0).natAbs)
        (s ^ 2 * v.natAbs * w.natAbs * (g 0 1).natAbs)
      simpa only [mul_assoc] using h'
    _ ≤ _ := by
      rw [pow_two V]
      have hS := Nat.add_le_add hS₁ hS₂
      rw [← Nat.mul_add] at hS
      exact Nat.add_le_add (Nat.add_le_add (hS.trans hDiag') hLower) hU


theorem left_reference_dyadic_skew {M U D T : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (q : TypeIILeftLevel)
    (hDv : (q.auxiliary : ℝ) ∈ Set.Icc D (2 * D))
    (hTv : (q.t : ℝ) ∈ Set.Icc T (2 * T)) :
    let R := M / (D * T * U)
    0 < R ∧ leftReferenceRadius M U q ≤ R ∧ R ≤ 4 * leftReferenceRadius M U q := by
  intro R
  have hD₀ := zero_lt_one.trans_le hD
  have hT₀ := zero_lt_one.trans_le hT
  have hd := hD₀.trans_le hDv.1
  have ht := hT₀.trans_le hTv.1
  have hd' : 0 < q.auxiliary := by exact_mod_cast hd
  have ht' : 0 < q.t := by exact_mod_cast ht
  have hPos : 0 < R := by unfold R; positivity
  unfold leftReferenceRadius
  rw [left_reference_long_scale_eq M q ht' hd',div_div]
  refine ⟨hPos,?_,?_⟩
  · exact div_le_div_of_nonneg_left hM.le (by positivity : 0 < D * T * U)
      (mul_le_mul_of_nonneg_right (mul_le_mul hDv.1 hTv.1 hT₀.le hd.le) hU.le)
  · have h₀ : 0 < (q.auxiliary : ℝ) * q.t * U := by positivity
    have h₁ : 0 < D * T * U := by positivity
    change M / (D * T * U) ≤ 4 * (M / ((q.auxiliary : ℝ) * q.t * U))
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ h₁ h₀).mpr
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul hDv.2 hTv.2 ht.le (by positivity : 0 ≤ 2 * D)) hU.le
    exact (mul_le_mul_of_nonneg_left h hM.le).trans_eq (by ring)


def leftReferenceDyadicCut (Z₁ : ℝ) : ℕ := ⌈161 * Z₁⌉₊


theorem left_reference_radius_into_common_box {r s Z₁ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hZ : 1 ≤ Z₁) (hrs : r ≤ 4 * s) (hsr : s ≤ r) (g : SL2Z)
    (h : skewedMatrixHeight s g ≤ (⌊40 * Z₁⌋₊ : ℝ) ^ 2) :
    skewedMatrixHeight r g ≤ (leftReferenceDyadicCut Z₁ : ℝ) ^ 2 := by
  have h0 := left_skew_height_comparable hr hs (by norm_num : (1 : ℝ) ≤ 4) hrs
    (hsr.trans (le_mul_of_one_le_left hr.le (by norm_num))) g
  have hLower : 161 * Z₁ ≤ leftReferenceDyadicCut Z₁ := Nat.le_ceil _
  have hUpper : (⌊40 * Z₁⌋₊ : ℝ) ≤ 40 * Z₁ := Nat.floor_le (by positivity)
  have h0' := pow_le_pow_left₀ (Nat.cast_nonneg _) hUpper 2
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 161 * Z₁) hLower 2
  have h2 := one_le_pow₀ hZ (n := 2)
  norm_num at h0 h0' h1
  linarith only [h,h0,h0',h1,h2]


set_option maxHeartbeats 2100000 in
theorem typeii_left_reference_box_power {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 1 ≤ A₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (A : Finset TypeIILeftLevel) (L : Finset ℤ)
      (V Tlim N₀ N₁ N₂ Smax H : ℕ) {M U Z₁ T D : ℝ},
      (hM : 0 < M) → (hU : 1 ≤ U) → 1 ≤ Z₁ → 1 ≤ T → 1 ≤ D →
      ∀ (Lq : TypeIILeftLevel → Finset ℤ) (u : TypeIILeftLevel → ℤ),
      (∀ v ∈ L, v.natAbs ≤ V) → (∀ q ∈ A, Lq q ⊆ L) →
      (∀ q ∈ A, (q.t : ℝ) ∈ Icc T (2 * T) ∧ (q.auxiliary : ℝ) ∈ Icc D (2 * D) ∧
        q.t ∈ Finset.Icc 1 Tlim ∧ q.common ∈ Finset.Icc 1 N₀ ∧
        q.first ∈ Finset.Icc 1 N₁ ∧ q.second ∈ Finset.Icc 1 N₂ ∧
        leftAuxiliaryDivides q ∧ leftLevelScale q ≤ Smax ∧ q.common * q.first * q.second ≤ H ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1) →
      let R := M / (D * T * U)
      let E := leftReferenceDyadicCut Z₁
      let B := max 1 ⌊3 * R * (E : ℝ)⌋₊
      let C := ⌊3 * (E : ℝ) / R⌋₊
      1 ≤ H → Smax * V * (6 * E) + C + Smax ^ 2 * V ^ 2 * B ≤ H →
      (H : ℝ) ≤ x ^ A₀ → (B : ℝ) ≤ x ^ A₀ → (V : ℝ) ≤ x ^ A₀ → ((6 * E : ℕ) : ℝ) ≤ x ^ A₀ →
      (∑ q ∈ A, finitePointReferenceEnergy (leftReferenceLevel q) Z₁ (Lq q)
        (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
          (left_reference_long_scale_pos hM q) (zero_lt_one.trans_le hU) (leftReferenceShift q (u q) v))
        (fun _ => 1)) ≤
        K * x ^ ε * ((Tlim * N₀ * (L.card : ℝ)) * (1 + R) *
          ((N₁ : ℝ) * N₂ + (N₁ + (N₂ : ℝ)) * (L.card : ℝ)) +
          (L.card : ℝ) ^ 2 * ((D * R)⁻¹ + (6 * (E : ℝ)) + 1)) := by
  obtain ⟨K,hK,hCount⟩ := typeii_left_weighted_power_box hε hA₀
  refine ⟨4 * dyadicEnvelopeCoefficient * K,by have := dyadic_envelope_coefficient_pos; positivity,?_⟩
  intro x hx A L V Tlim N₀ N₁ N₂ Smax H M U Z₁ T D hM hU hZ hT hD Lq u hL hLq hA R E B C
    hH hBound hHx hBx hVx hZx
  have hU₀ := zero_lt_one.trans_le hU
  have hR : 0 < R := div_pos hM (by positivity)
  have hHelp (q : TypeIILeftLevel) (hq : q ∈ A) :
      0 < leftLevelScale q ∧ IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 := by
    obtain ⟨_,_,ht,hn₀,_,_,hd,_,_,hcop,hU⟩ := hA q hq
    have ht₀ : 0 < q.t := (Finset.mem_Icc.mp ht).1
    have hn₀' : 0 < q.common := (Finset.mem_Icc.mp hn₀).1
    have hd₀ := hd.1
    exact ⟨by unfold leftLevelScale; positivity,hcop,hU⟩
  obtain ⟨S,hS,hEq⟩ := left_reference_energies_finite hM hU hZ A Lq u hHelp
  have hE : 1 ≤ E := by
    have h₀ : (1 : ℝ) ≤ 161 * Z₁ := by linarith only [hZ]
    exact_mod_cast h₀.trans (Nat.le_ceil (161 * Z₁))
  have hS' (p : TypeIILeftPoint) (hp : p ∈ S) : TypeIILeftBox L Tlim N₀ N₁ N₂ (6 * E) B H D p := by
    obtain ⟨hpA,hv,hw,hCon,hHeight⟩ := hS p hp
    obtain ⟨ht,hd,ht',hn₀,hn₁,hn₂,hAux,hScale,hLevel,hCoprime,hInv⟩ := hA p.level hpA
    have hR' := left_reference_radius_pos hM hU₀ p.level
    obtain ⟨_,hLow,hHigh⟩ := left_reference_dyadic_skew hM hU₀ hD hT p.level hd ht
    have hRad := left_reference_radius_into_common_box hR hR' hZ hHigh hLow p.relative hHeight
    obtain ⟨hDiag,hUpp,hLow'⟩ := typeI_radius_support_entries hR hE p.relative hRad
    have hUpp' : (p.relative 0 1).natAbs ≤ B := hUpp.trans (le_max_right _ _)
    have hCL : C ≤ H := by have := hBound; omega
    have hv' := hLq p.level hpA hv
    have hw' := hLq p.level hpA hw
    have hNat := left_shear_key_nat_abs_bound hDiag hUpp' hLow' (hL _ hv') (hL _ hw')
      (s := leftLevelScale p.level)
    have hK' : (leftPointKey p).natAbs ≤ H := by
      refine hNat.trans (?_ : leftLevelScale p.level * V * (6 * E) + C +
        leftLevelScale p.level ^ 2 * V ^ 2 * B ≤ H)
      exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right (6 * E) (Nat.mul_le_mul_right V hScale)) C)
        (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (V ^ 2) (Nat.pow_le_pow_left hScale 2)))).trans hBound
    exact ⟨hv',hw',ht',hn₀,hn₁,hn₂,hAux,hd.1,hCon,hDiag,hUpp',hLow'.trans hCL,hK',hLevel⟩
  rw [hEq]
  have hEnvelope (p : TypeIILeftPoint) (hp : p ∈ S) :
      dyadicReferenceSmoothEnvelope Z₁
        ((diagonalSkewFrame (leftReferenceRadius M U p.level) (left_reference_radius_pos hM hU₀ p.level))⁻¹ *
          realHeegnerMatrix p.relative *
          diagonalSkewFrame (leftReferenceRadius M U p.level) (left_reference_radius_pos hM hU₀ p.level)) ≤
        (4 * dyadicEnvelopeCoefficient) * (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹ := by
    let r := leftReferenceRadius M U p.level
    have hr := left_reference_radius_pos hM hU₀ p.level
    let D₀ := diagonalSkewFrame r hr
    have hBase := dyadic_envelope_div_coefficient_le (R := Z₁) (D₀⁻¹ * realHeegnerMatrix p.relative * D₀)
    rw [frame_radial_real_skew hr] at hBase
    have hBase' := (div_le_iff₀ dyadic_envelope_coefficient_pos).mp hBase
    obtain ⟨_,hLow,hHigh⟩ := left_reference_dyadic_skew hM hU₀ hD hT p.level
      (hA p.level (hS p hp).1).2.1 (hA p.level (hS p hp).1).1
    have hEnv := left_skew_envelope_comparable hR hr (by norm_num : (1 : ℝ) ≤ 4) hHigh
      (hLow.trans (le_mul_of_one_le_left hR.le (by norm_num))) p.relative
    calc
      _ ≤ (Real.sqrt (1 + skewedMatrixHeight r p.relative))⁻¹ * dyadicEnvelopeCoefficient := hBase'
      _ ≤ (4 * (Real.sqrt (1 + skewedMatrixHeight R p.relative))⁻¹) * dyadicEnvelopeCoefficient :=
        mul_le_mul_of_nonneg_right hEnv dyadic_envelope_coefficient_pos.le
      _ = _ := by ring
  refine (Finset.sum_le_sum hEnvelope).trans ?_
  rw [← Finset.mul_sum]
  have h := hCount x hx S L Tlim N₀ N₁ N₂ V (6 * E) B H hH (le_max_left _ _) hHx hBx hVx hZx
    (zero_lt_one.trans_le hD) hR hL hS'
  refine (mul_le_mul_of_nonneg_left h (by have := dyadic_envelope_coefficient_pos; positivity)).trans_eq ?_
  push_cast
  ring


def nonzeroSignedEntries (B : ℕ) : Finset ℤ := (boundedSignedEntries B).filter (· ≠ 0)


theorem card_nonzero_signed_entries (B : ℕ) : (nonzeroSignedEntries B).card = 2 * B := by
  have he : nonzeroSignedEntries B = (boundedSignedEntries B).erase 0 := by
    ext u
    simp only [nonzeroSignedEntries,Finset.mem_filter,Finset.mem_erase, and_comm]
  have hZ : (0 : ℤ) ∈ boundedSignedEntries B := mem_bounded_signed_entries.mpr (by simp)
  rw [he, Finset.card_erase_of_mem hZ, boundedSignedEntries, Int.card_Icc]
  omega


def leftLevelDyadicCell (q : TypeIILeftLevel) : ℕ × ℕ × ℕ :=
  (Nat.log 2 q.t, Nat.log 2 q.common, Nat.log 2 q.auxiliary)


theorem natural_log_dyadic_cell {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ∈ Icc ((2 ^ Nat.log 2 n : ℕ) : ℝ) (2 * ((2 ^ Nat.log 2 n : ℕ) : ℝ)) := by
  refine ⟨by exact_mod_cast Nat.pow_log_le_self 2 hn.ne',?_⟩
  have h := (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  rw [pow_succ'] at h
  exact_mod_cast h


theorem left_level_energy_sum_dyadic {S : Finset TypeIILeftLevel} (F : TypeIILeftLevel → ℝ) (X : ℕ)
    (hN : ∀ q ∈ S, q.t ≤ X ∧ q.common ≤ X ∧ q.auxiliary ≤ X) {E : ℝ}
    (hCell : ∀ c : ℕ × ℕ × ℕ, (∑ q ∈ S.filter (fun q => leftLevelDyadicCell q = c), F q) ≤ E) :
    (∑ q ∈ S, F q) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 * E := by
  let H := Finset.range (Nat.log 2 X + 1)
  let I := H ×ˢ (H ×ˢ H)
  have hMaps : (S : Set TypeIILeftLevel).MapsTo leftLevelDyadicCell I := by
    intro q hq
    obtain ⟨hT,hC,hD⟩ := hN q hq
    change leftLevelDyadicCell q ∈ I
    have h (n : ℕ) (hn : n ≤ X) : Nat.log 2 n ∈ H :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hn))
    exact Finset.mem_product.mpr ⟨h _ hT,Finset.mem_product.mpr ⟨h _ hC,h _ hD⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  calc
    _ ≤ ∑ i ∈ I, E := Finset.sum_le_sum fun i _ => hCell i
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,I,Finset.card_product,H,Finset.card_range,Nat.cast_mul]
      ring


theorem dyadic_left_energy_cell_count_absorption {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ X : ℕ, (X : ℝ) ≤ x ^ A →
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 3 ≤ x ^ ε := by
  let b := ε / 4
  have hb : 0 < b := div_pos hε (by norm_num)
  let C := 1 + A / (Real.log 2 * b)
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_rpow_atTop hb).eventually_ge_atTop (C ^ 3)] with x hx hPow
  intro X hX
  have hx₀ := zero_lt_one.trans hx
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := LpfBaselineDensity.dyadic_nat_log_le_logarithm hx hA.le hX
  have hL := Real.log_le_rpow_div hx₀.le hb
  have hOne := Real.one_le_rpow hx.le hb.le
  have hA₂ : 0 ≤ A / Real.log 2 := div_nonneg hA.le h₂.le
  have hLog : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ C * x ^ b := by
    have h' := mul_le_mul_of_nonneg_left hL hA₂
    refine h.trans ((add_le_add hOne h').trans_eq ?_)
    dsimp only [C]
    rw [add_mul, one_mul]
    ring
  calc
    _ ≤ (C * x ^ b) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLog _
    _ = C ^ 3 * x ^ (b * 3) := by
      rw [mul_pow, show (x ^ b) ^ 3 = x ^ (b * 3) by
        simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hx₀.le b 3).symm]
    _ ≤ x ^ b * x ^ (b * 3) := mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, show b + b * 3 = ε by unfold b; ring]


theorem typeii_mixed_left_dyadic_budget
    {M N U V K T N₀ T' N₀' N₁ N₂ D R L Z B : ℝ}
    (hM : 0 < M) (hN : 1 ≤ N) (hMU : M ≤ U) (hUV : U ≤ V)
    (hK : 1 ≤ K) (hV : V ≤ K * M * N) (hVN : V ≤ M * N ^ 2)
    (hT : 1 ≤ T) (hN₀ : 1 ≤ N₀) (hT' : 0 ≤ T') (hN₀' : 0 ≤ N₀')
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    (hD : 1 ≤ D) (hR : 0 < R) (hR₁ : R ≤ 1) (hB : 1 ≤ B)
    (hTmax : T' ≤ B * T) (hN₀max : N₀' ≤ B * N₀)
    (hN₁max : N₁ ≤ 2 * N / (T * N₀)) (hN₂max : N₂ ≤ 2 * N / (T * N₀))
    (hLmax : L ≤ B * (10 * (V / M) / (T * N₀)))
    (hZmax : Z ≤ B * (1 + M * N ^ 2 / V))
    (hSkew : M / (2 * T * U) ≤ D * R) :
    T' * N₀' * L * (1 + R) * (N₁ * N₂ + (N₁ + N₂) * L) + L ^ 2 * ((D * R)⁻¹ + Z) ≤
      3200 * B ^ 4 * K ^ 2 * (V / M * N ^ 2) := by
  have hB₀ := zero_lt_one.trans_le hB
  let L₀ := L / B
  let Z₀ := Z / B
  have hL₀ : 0 ≤ L₀ := div_nonneg hL hB₀.le
  have hZ₀ : 0 ≤ Z₀ := div_nonneg hZ hB₀.le
  have hLID : L = B * L₀ := by unfold L₀; field_simp [hB₀.ne']
  have hZID : Z = B * Z₀ := by unfold Z₀; field_simp [hB₀.ne']
  have hS := typeII_mixed_lower_energy_scales hM hN hMU hUV hK hV hVN hT hN₀ hN₁ hN₂ hL₀ hZ₀ hD hR hR₁
    hN₁max hN₂max ((div_le_iff₀ hB₀).mpr (by simpa only [mul_comm B] using hLmax))
    ((div_le_iff₀ hB₀).mpr (by simpa only [mul_comm B] using hZmax)) hSkew
  let E₁ := T * N₀ * L₀ * (1 + R) * (N₁ * N₂ + (N₁ + N₂) * L₀)
  let E₂ := L₀ ^ 2 * ((D * R)⁻¹ + Z₀)
  have hD₀ := zero_lt_one.trans_le hD
  have hQ : 0 ≤ (D * R)⁻¹ := by positivity
  have hBracket : N₁ * N₂ + (N₁ + N₂) * L ≤ B * (N₁ * N₂ + (N₁ + N₂) * L₀) := by
    rw [hLID,mul_add]
    have h := mul_le_mul_of_nonneg_right hB (mul_nonneg hN₁ hN₂)
    linarith only [h]
  have hTime : T' * N₀' ≤ (B * T) * (B * N₀) := mul_le_mul hTmax hN₀max hN₀' (by positivity)
  have hE₁ : T' * N₀' * L * (1 + R) * (N₁ * N₂ + (N₁ + N₂) * L) ≤ B ^ 4 * E₁ := calc
    _ ≤ (B * T) * (B * N₀) * L * (1 + R) * (B * (N₁ * N₂ + (N₁ + N₂) * L₀)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTime hL) (by positivity))
        hBracket (by positivity) (by positivity)
    _ = _ := by
      conv_lhs => rw [hLID]
      unfold E₁
      ring
  have hE₂ : L ^ 2 * ((D * R)⁻¹ + Z) ≤ B ^ 4 * E₂ := by
    have hZ' : (D * R)⁻¹ + Z ≤ B * ((D * R)⁻¹ + Z₀) := by
      conv_lhs => rw [hZID]
      rw [mul_add]
      have h := mul_le_mul_of_nonneg_right hB hQ
      linarith only [h]
    calc
      _ ≤ L ^ 2 * (B * ((D * R)⁻¹ + Z₀)) := mul_le_mul_of_nonneg_left hZ' (sq_nonneg _)
      _ = B ^ 3 * E₂ := by
        conv_lhs => rw [hLID]
        unfold E₂
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) (by unfold E₂; positivity)
  have hE : E₁ + E₂ ≤ 3200 * K ^ 2 * (V / M * N ^ 2) := by
    unfold E₁ E₂
    convert hS using 1
    ring
  exact (add_le_add hE₁ hE₂).trans (by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ B ^ 4)).trans_eq (by ring))


theorem typeii_mixed_auxiliary_scales {x M N U V : ℝ} (hx : 2 ≤ x) (hM : 0 < M) (hN : 1 ≤ N)
    (hMU : M ≤ U) (hUV : U ≤ V) (hV : V ≤ x ^ (3 : ℕ)) (hNx : N ≤ x) :
    let Z₀ := 1 + U * V / (M * N ^ 2 * (1 + N ^ 2))
    let Z₁ := 1 + M * N ^ 2 / V
    let Z₂ := 1 + N ^ 2
    1 ≤ Z₀ ∧ 1 ≤ Z₁ ∧ 1 ≤ Z₂ ∧ U ≤ Z₀ * Z₁ * Z₂ ∧ Z₁ * Z₂ ≤ x ^ (8 : ℕ) := by
  intro Z₀ Z₁ Z₂
  have hN₀ := zero_lt_one.trans_le hN
  have hU := hM.trans_le hMU
  have hV₀ := hU.trans_le hUV
  have hQ : 0 < M * N ^ 2 * Z₂ := by unfold Z₂; positivity
  have hZ₀ : 1 ≤ Z₀ := le_add_of_nonneg_right (by positivity)
  have hZ₁ : 1 ≤ Z₁ := le_add_of_nonneg_right (by positivity)
  have hZ₂ : 1 ≤ Z₂ := le_add_of_nonneg_right (sq_nonneg N)
  have hProd : U * V / (M * N ^ 2 * Z₂) * (M * N ^ 2 / V) * Z₂ = U := by
    field_simp [hM.ne',hN₀.ne',hV₀.ne',(zero_lt_one.trans_le hZ₂).ne'] <;> ring
  have hWin : U ≤ Z₀ * Z₁ * Z₂ := by
    calc
      U = U * V / (M * N ^ 2 * Z₂) * (M * N ^ 2 / V) * Z₂ := hProd.symm
      _ ≤ Z₀ * Z₁ * Z₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
          (by positivity) (zero_le_one.trans hZ₀)) (zero_le_one.trans hZ₂)
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hN₂ : N ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hN₀.le hNx 2
  have hMN : M * N ^ 2 / V ≤ N ^ 2 := (div_le_iff₀ hV₀).mpr
    (by rw [mul_comm (N ^ 2) V]; exact mul_le_mul_of_nonneg_right (hMU.trans hUV) (sq_nonneg _))
  have hZx : Z₂ ≤ x ^ (3 : ℕ) := by
    have h := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    unfold Z₂
    nlinarith only [h,hN₂,one_le_pow₀ hx₁ (n := 2)]
  have hZ₁x : Z₁ ≤ x ^ (3 : ℕ) := (add_le_add le_rfl hMN).trans hZx
  have hPr := mul_le_mul hZ₁x hZx ((zero_le_one.trans hZ₂)) (pow_nonneg hx₀.le _)
  have h' : x ^ (3 : ℕ) * x ^ (3 : ℕ) ≤ x ^ (8 : ℕ) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hx₁ (by decide)
  exact ⟨hZ₀,hZ₁,hZ₂,hWin,hPr.trans h'⟩


theorem typeii_mixed_logarithmic_power {x U N M V ν : ℝ} (hx : 2 ≤ x) (hν : 0 < ν)
    (hU : 1 ≤ U) (hUx : U ≤ x ^ (3 : ℕ)) (hN : 1 ≤ N) (hNx : N ≤ x)
    (hM : 0 < M) (hMU : M ≤ U) (hUV : U ≤ V) (hVx : V ≤ x ^ (3 : ℕ)) :
    let ε := ν / 256
    let R := 16 * x ^ (ν / 16)
    let Z₁ := 1 + M * N ^ 2 / V
    let Z₂ := 1 + N ^ 2
    (1 + Real.log U) * (Z₁ * Z₂) ^ ε * x ^ (2 * ε) * R ≤
      (16 * (1 + 384 / ν)) * x ^ (ν / 8) := by
  intro ε R Z₁ Z₂
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have he : 0 ≤ ε := by unfold ε; positivity
  have hZ := typeii_mixed_auxiliary_scales hx hM hN hMU hUV hVx hNx
  have hL := Real.log_le_log (zero_lt_one.trans_le hU) hUx
  rw [Real.log_pow,Nat.cast_ofNat] at hL
  have hℓ := Real.log_le_rpow_div hx₀.le (show 0 < ν / 128 by positivity)
  have hOne := Real.one_le_rpow hx₁ (show (0 : ℝ) ≤ ν / 128 by positivity)
  have hLog : 1 + Real.log U ≤ (1 + 384 / ν) * x ^ (ν / 128) := by
    have h := hℓ.trans_eq (show x ^ (ν / 128) / (ν / 128) = 128 / ν * x ^ (ν / 128) by
      field_simp [hν.ne'] <;> ring)
    rw [add_mul, one_mul, show (384 / ν : ℝ) * x ^ (ν / 128) = 3 * (128 / ν * x ^ (ν / 128)) by ring]
    linarith only [hL,h,hOne]
  have hZ₁₂ : 0 ≤ Z₁ * Z₂ := mul_nonneg (zero_le_one.trans hZ.2.1) (zero_le_one.trans hZ.2.2.1)
  have hZP : (Z₁ * Z₂) ^ ε ≤ x ^ (8 * ε) := by
    have h := Real.rpow_le_rpow hZ₁₂ hZ.2.2.2.2 he
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, Nat.cast_ofNat] at h
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ (1 + 384 / ν) * x ^ (ν / 128) * x ^ (8 * ε) * x ^ (2 * ε) * R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hLog hZP (Real.rpow_nonneg hZ₁₂ _) (by positivity)) (by positivity)) hR
    _ = (16 * (1 + 384 / ν)) * x ^ (ν / 128 + 8 * ε + 2 * ε + ν / 16) := by
      unfold R
      simp only [Real.rpow_add hx₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by unfold ε; linarith only [hν]))
      (by positivity)


theorem typeii_left_box_polynomial_budget {x M U V T D N₀ Z₁ : ℝ} (hx : 162 ≤ x)
    (hM : 1 ≤ M) (hMU : M ≤ U) (hUV : U ≤ V) (hVx : V ≤ x ^ (3 : ℕ))
    (hT : T ∈ Set.Icc (1 : ℝ) (x ^ (3 : ℕ))) (hD : D ∈ Set.Icc (1 : ℝ) (x ^ (3 : ℕ)))
    (hN₀ : 1 ≤ N₀) (hZ₁ : Z₁ ∈ Set.Icc (1 : ℝ) (x ^ (3 : ℕ)))
    (Smax : ℕ) (hSmax : (Smax : ℝ) ≤ x ^ (8 : ℕ)) :
    let R := M / (D * T * U)
    let E := leftReferenceDyadicCut Z₁
    let B := max 1 ⌊3 * R * (E : ℝ)⌋₊
    let C := ⌊3 * (E : ℝ) / R⌋₊
    let H := ⌊x ^ (30 : ℕ)⌋₊
    let V₀ := ⌊4 * V / (M * (T * N₀))⌋₊
    1 ≤ H ∧ Smax * V₀ * (6 * E) + C + Smax ^ 2 * V₀ ^ 2 * B ≤ H ∧
      (H : ℝ) ≤ x ^ (30 : ℕ) ∧ (B : ℝ) ≤ x ^ (30 : ℕ) ∧
      (V₀ : ℝ) ≤ x ^ (30 : ℕ) ∧ ((6 * E : ℕ) : ℝ) ≤ x ^ (30 : ℕ) := by
  intro R E B C H V₀
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 162).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hM₀ := zero_lt_one.trans_le hM
  have hT₀ := zero_lt_one.trans_le hT.1
  have hD₀ := zero_lt_one.trans_le hD.1
  have hU := hM₀.trans_le hMU
  have hV := hU.trans_le hUV
  have hRx : 0 < R := div_pos hM₀ (by positivity)
  have hR₁ : R ≤ 1 := (div_le_one (by positivity)).2 (by
    calc
      M ≤ U := hMU
      _ ≤ D * T * U := le_mul_of_one_le_left hU.le (one_le_mul_of_one_le_of_one_le hD.1 hT.1))
  have hE : (E : ℝ) ≤ x ^ (4 : ℕ) := by
    have hZ₀ : 0 ≤ Z₁ := zero_le_one.trans hZ₁.1
    have h₁ := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161) hZ₀)
    have h₂ := mul_le_mul_of_nonneg_right hx (pow_nonneg hx₀.le 3)
    have h₃ := mul_le_mul_of_nonneg_left hZ₁.2 (show 0 ≤ (161 : ℝ) by norm_num)
    have h₄ := one_le_pow₀ hx₁ (n := 3)
    change (E : ℝ) < 161 * Z₁ + 1 at h₁
    nlinarith only [h₁,h₂,h₃,h₄]
  have h6 : ((6 * E : ℕ) : ℝ) ≤ x ^ (5 : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ x * x ^ (4 : ℕ) := mul_le_mul ((by norm_num : (6 : ℝ) ≤ 162).trans hx) hE
        (Nat.cast_nonneg _) hx₀.le
      _ = _ := by ring
  have hV₀ : (V₀ : ℝ) ≤ x ^ (4 : ℕ) := by
    have hDen : 1 ≤ M * (T * N₀) := one_le_mul_of_one_le_of_one_le hM
      (one_le_mul_of_one_le_of_one_le hT.1 hN₀)
    have hNum : 0 ≤ 4 * V := by positivity
    have hF : (V₀ : ℝ) ≤ 4 * V / (M * (T * N₀)) := Nat.floor_le (by positivity)
    calc
      _ ≤ 4 * V := hF.trans (div_le_self hNum hDen)
      _ ≤ x * x ^ (3 : ℕ) := mul_le_mul ((by norm_num : (4 : ℝ) ≤ 162).trans hx) hVx hV.le hx₀.le
      _ = _ := by ring
  have hB : (B : ℝ) ≤ x ^ (5 : ℕ) := by
    dsimp only [B]
    rw [Nat.cast_max,Nat.cast_one]
    apply max_le (one_le_pow₀ hx₁)
    refine (Nat.floor_le (show 0 ≤ 3 * R * (E : ℝ) by positivity)).trans ?_
    calc
      _ ≤ 3 * (1 : ℝ) * x ^ (4 : ℕ) := mul_le_mul
        (mul_le_mul_of_nonneg_left hR₁ (by norm_num)) hE (Nat.cast_nonneg _) (by norm_num)
      _ ≤ x * x ^ (4 : ℕ) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 162).trans hx) (pow_nonneg hx₀.le _)
      _ = _ := by ring
  have hInv : R⁻¹ ≤ x ^ (9 : ℕ) := by
    dsimp only [R]
    rw [inv_div]
    calc
      _ ≤ D * T * U := div_le_self (by positivity) hM
      _ ≤ x ^ (3 : ℕ) * x ^ (3 : ℕ) * x ^ (3 : ℕ) :=
        mul_le_mul (mul_le_mul hD.2 hT.2 hT₀.le (pow_nonneg hx₀.le _))
          (hUV.trans hVx) hU.le (by positivity)
      _ = _ := by ring
  have hC : (C : ℝ) ≤ x ^ (14 : ℕ) := by
    refine (Nat.floor_le (show 0 ≤ 3 * (E : ℝ) / R by positivity)).trans ?_
    rw [div_eq_mul_inv]
    calc
      _ ≤ (3 * x ^ (4 : ℕ)) * x ^ (9 : ℕ) := mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num))
        hInv (inv_nonneg.mpr hRx.le) (by positivity)
      _ ≤ (x * x ^ (4 : ℕ)) * x ^ (9 : ℕ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 162).trans hx) (pow_nonneg hx₀.le _))
        (pow_nonneg hx₀.le _)
      _ = _ := by ring
  have hFirst : ((Smax * V₀ * (6 * E) : ℕ) : ℝ) ≤ x ^ (17 : ℕ) := by
    push_cast
    have hm := mul_le_mul hSmax hV₀ (Nat.cast_nonneg _) (pow_nonneg hx₀.le _)
    have h := mul_le_mul hm h6 (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hx₀.le 8) (pow_nonneg hx₀.le 4))
    push_cast at h
    convert h using 1 <;> ring
  have hLast : ((Smax ^ 2 * V₀ ^ 2 * B : ℕ) : ℝ) ≤ x ^ (29 : ℕ) := by
    push_cast
    have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hSmax 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hV₀ 2) (sq_nonneg _) (sq_nonneg _)
    have h := mul_le_mul hm hB (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    convert h using 1 <;> ring
  have hPow (n : ℕ) (hn : n ≤ 30) : x ^ n ≤ x ^ (30 : ℕ) := pow_le_pow_right₀ hx₁ hn
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using one_le_pow₀ hx₁ (n := 30)), Nat.le_floor ?_,
    Nat.floor_le (pow_nonneg hx₀.le _),hB.trans (hPow 5 (by decide)),hV₀.trans (hPow 4 (by decide)),
    h6.trans (hPow 5 (by decide))⟩
  push_cast
  calc
    _ ≤ x ^ (17 : ℕ) + x ^ (14 : ℕ) + x ^ (29 : ℕ) := by
      have h := add_le_add (add_le_add hFirst hC) hLast
      push_cast at h
      exact h
    _ ≤ x ^ (29 : ℕ) + x ^ (29 : ℕ) + x ^ (29 : ℕ) :=
      (add_le_add (add_le_add (pow_le_pow_right₀ hx₁ (by decide)) (pow_le_pow_right₀ hx₁ (by decide))) le_rfl)
    _ = 3 * x ^ (29 : ℕ) := by ring
    _ ≤ x * x ^ (29 : ℕ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 162).trans hx) (pow_nonneg hx₀.le 29)
    _ = x ^ (30 : ℕ) := (pow_succ' x 29).symm


theorem typeII_square_root_shift_dvd_iff (q l t : ℤ) :
    q ∣ (l + q * t) ^ 2 + 1 ↔ q ∣ l ^ 2 + 1 := by
  have hD : q ∣ (l + q * t) ^ 2 - l ^ 2 := by
    use t * (2 * l + q * t)
    ring
  have hEq : (l + q * t) ^ 2 + 1 = (l ^ 2 + 1) + ((l + q * t) ^ 2 - l ^ 2) := by ring
  rw [hEq]
  constructor
  · intro h
    convert dvd_sub h hD using 1 <;> ring
  · intro h
    exact dvd_add h hD


theorem typeii_unreduced_shift_root_condition {m b c : ℕ}
    (hbc : b.Coprime c) (r v z : ℤ) (hr : (c : ℤ) ∣ (b : ℤ) * r - 1) :
    let l₁ := z + (m : ℤ) * b * r * v
    let l₂ := l₁ - (m : ℤ) * v
    (((m * b : ℕ) : ℤ) ∣ l₁ ^ 2 + 1 ∧ ((m * c : ℕ) : ℤ) ∣ l₂ ^ 2 + 1) ↔
      (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1) := by
  intro l₁ l₂
  obtain ⟨u, hu⟩ := hr
  have he₁ : l₁ = z + ((m * b : ℕ) : ℤ) * (r * v) := by dsimp only [l₁]; push_cast; ring
  have he₂ : l₂ = z + ((m * c : ℕ) : ℤ) * (u * v) := by
    dsimp only [l₂,l₁]
    push_cast
    linear_combination ((m : ℤ) * v) * hu
  rw [he₁, he₂, typeII_square_root_shift_dvd_iff, typeII_square_root_shift_dvd_iff]
  have hc : (m * b).lcm (m * c) = m * b * c := by
    rw [Nat.lcm_mul_left, hbc.lcm_eq_mul, mul_assoc]
  rw [← Int.coe_lcm_dvd_iff, Int.lcm_natCast_natCast, hc]


def typeIIPairedIntegerRoots (m b c : ℕ) (P Q : Finset ℤ) : Finset (ℤ × ℤ) :=
  (P ×ˢ Q).filter fun z => (m : ℤ) ∣ z.1 - z.2 ∧
    (((m * b : ℕ) : ℤ) ∣ z.1 ^ 2 + 1) ∧ (((m * c : ℕ) : ℤ) ∣ z.2 ^ 2 + 1)


def typeIIUnreducedShiftPairs (m b c : ℕ) (r : ℤ) (P Q V : Finset ℤ) : Finset (ℤ × ℤ) :=
  (V.sigma fun v => (P.image fun l => l - (m : ℤ) * b * r * v).filter fun z =>
    z + (m : ℤ) * b * r * v - (m : ℤ) * v ∈ Q ∧ (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1)).image
      fun p => (p.1,p.2)


theorem typeii_unreduced_shift_mem {m b c : ℕ} {r : ℤ} {P Q V : Finset ℤ} {v z : ℤ} :
    (v,z) ∈ typeIIUnreducedShiftPairs m b c r P Q V ↔
      v ∈ V ∧ z + (m : ℤ) * b * r * v ∈ P ∧ z + (m : ℤ) * b * r * v - (m : ℤ) * v ∈ Q ∧
        (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1) := by
  change _ ↔ _
  simp only [typeIIUnreducedShiftPairs, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v',z'⟩, ⟨hv,⟨⟨l,hl,he⟩,hZ⟩⟩,hV,hz⟩
    dsimp only at hv hZ he hV hz
    subst v'; subst z
    obtain rfl : l = z' + (m : ℤ) * b * r * v := by linarith only [he]
    exact ⟨hv,hl,hZ⟩
  · rintro ⟨hv,h₁,h₂,hZ⟩
    refine ⟨⟨v,z⟩,⟨hv,⟨⟨z + (m : ℤ) * b * r * v,h₁,?_⟩,h₂,hZ⟩⟩,rfl,rfl⟩
    ring


theorem typeii_shift_root_pair_reindex {m b c : ℕ} (hm : 0 < m) (hbc : b.Coprime c) {r : ℤ}
    (hr : (c : ℤ) ∣ (b : ℤ) * r - 1) (P Q V : Finset ℤ) (F : ℤ → ℤ → ℂ)
    (hV : ∀ l ∈ typeIIPairedIntegerRoots m b c P Q, F l.1 l.2 ≠ 0 → (l.1 - l.2) / (m : ℤ) ∈ V) :
    (∑ l ∈ typeIIPairedIntegerRoots m b c P Q, F l.1 l.2) =
      ∑ i ∈ typeIIUnreducedShiftPairs m b c r P Q V,
        F (i.2 + (m : ℤ) * b * r * i.1) (i.2 + (m : ℤ) * b * r * i.1 - (m : ℤ) * i.1) := by
  let S := typeIIPairedIntegerRoots m b c P Q
  let T := typeIIUnreducedShiftPairs m b c r P Q V
  let T' := S.filter fun l : ℤ × ℤ => (l.1 - l.2) / (m : ℤ) ∈ V
  let g (i : ℤ × ℤ) : ℤ × ℤ := (i.2 + (m : ℤ) * b * r * i.1,
    i.2 + (m : ℤ) * b * r * i.1 - (m : ℤ) * i.1)
  have hm₀ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgV (i : ℤ × ℤ) : ((g i).1 - (g i).2) / (m : ℤ) = i.1 := by
    have hDiff : (g i).1 - (g i).2 = i.1 * (m : ℤ) := by dsimp only [g]; ring
    rw [hDiff, Int.mul_ediv_cancel _ hm₀]
  have hG (i : ℤ × ℤ) (hi : i ∈ T) : g i ∈ T' := by
    obtain ⟨hv,hP,hQ,hZ⟩ := typeii_unreduced_shift_mem.mp hi
    have hD : (m : ℤ) ∣ (g i).1 - (g i).2 := ⟨i.1, by dsimp only [g]; ring⟩
    have hroot := (typeii_unreduced_shift_root_condition hbc r i.1 i.2 hr).2 hZ
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP,hQ⟩,hD,hroot⟩,
      by rwa [hgV]⟩
  have hInj : Function.Injective g := by
    intro i j hij
    have hV : i.1 = j.1 := (hgV i).symm.trans ((congrArg (fun w : ℤ × ℤ => (w.1 - w.2) / (m : ℤ)) hij).trans (hgV j))
    have hFirst := congrArg Prod.fst hij
    change i.2 + (m : ℤ) * b * r * i.1 = j.2 + (m : ℤ) * b * r * j.1 at hFirst
    rw [hV] at hFirst
    exact Prod.ext hV (add_right_cancel hFirst)
  have hSurj (l : ℤ × ℤ) (hl : l ∈ T') : ∃ i ∈ T, g i = l := by
    obtain ⟨hl',hv⟩ := Finset.mem_filter.mp hl
    obtain ⟨hp,hD,hR₁,hR₂⟩ := Finset.mem_filter.mp hl'
    let v := (l.1 - l.2) / (m : ℤ)
    let z := l.1 - (m : ℤ) * b * r * v
    have hDiff : (m : ℤ) * v = l.1 - l.2 := (mul_comm _ _).trans (Int.ediv_mul_cancel hD)
    have h₁ : z + (m : ℤ) * b * r * v = l.1 := by dsimp only [z]; ring
    have h₂ : z + (m : ℤ) * b * r * v - (m : ℤ) * v = l.2 := by rw [h₁,hDiff]; ring
    have hC := (Finset.mem_product.mp hp)
    have hRoot := (typeii_unreduced_shift_root_condition hbc r v z hr).1
      (show (((m * b : ℕ) : ℤ) ∣ (z + (m : ℤ) * b * r * v) ^ 2 + 1) ∧
        (((m * c : ℕ) : ℤ) ∣ (z + (m : ℤ) * b * r * v - (m : ℤ) * v) ^ 2 + 1) from
        ⟨h₁.symm ▸ hR₁,h₂.symm ▸ hR₂⟩)
    exact ⟨(v,z),typeii_unreduced_shift_mem.mpr ⟨hv,h₁.symm ▸ hC.1,h₂.symm ▸ hC.2,hRoot⟩,Prod.ext h₁ h₂⟩
  have he : (∑ l ∈ S, F l.1 l.2) = ∑ l ∈ T', F l.1 l.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hNot => ?_
    by_contra h
    exact hNot (Finset.mem_filter.mpr ⟨hl,hV l hl h⟩)
  exact he.trans (Finset.sum_bij (s := T) (t := T') (fun i _ => g i) hG
    (fun i _ j _ hij => hInj hij) (fun l hl => by
      obtain ⟨i,hi,he⟩ := hSurj l hl
      exact ⟨i,hi,he⟩) (fun i _ => rfl)).symm


theorem typeii_unreduced_shift_sum_rows (m b c : ℕ) (r : ℤ) (P Q V : Finset ℤ) (F : ℤ → ℤ → ℂ) :
    (∑ i ∈ typeIIUnreducedShiftPairs m b c r P Q V, F i.1 i.2) =
      ∑ v ∈ V, ∑ z ∈ (P.image fun l => l - (m : ℤ) * b * r * v).filter (fun z =>
        z + (m : ℤ) * b * r * v - (m : ℤ) * v ∈ Q ∧ (((m * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1)), F v z := by
  unfold typeIIUnreducedShiftPairs
  rw [Finset.sum_image (fun p _ q _ h => by cases p; cases q; cases h; rfl),Finset.sum_sigma']


theorem typeii_sum_of_two_finite_supports {A : Type*} [DecidableEq A] (P Q : Finset A) (F : A → ℂ)
    (hP : ∀ a ∈ Q, a ∉ P → F a = 0) (hQ : ∀ a ∈ P, a ∉ Q → F a = 0) :
    (∑ a ∈ P, F a) = ∑ a ∈ Q, F a := by
  have hl : P ∩ Q ⊆ P := Finset.inter_subset_left
  have hr : P ∩ Q ⊆ Q := Finset.inter_subset_right
  have h₁ : (∑ a ∈ P ∩ Q, F a) = ∑ a ∈ P, F a := Finset.sum_subset hl fun a ha h =>
    hQ a ha (fun hq => h (Finset.mem_inter.mpr ⟨ha,hq⟩))
  have h₂ : (∑ a ∈ P ∩ Q, F a) = ∑ a ∈ Q, F a := Finset.sum_subset hr fun a ha h =>
    hP a ha (fun hp => h (Finset.mem_inter.mpr ⟨hp,ha⟩))
  exact h₁.symm.trans h₂


theorem cast_integer_outside_window_zero (w : ℝ → ℂ) (hw : Function.support w ⊆ Icc 1 2)
    {U : ℝ} (hU : 0 < U) (l : ℤ) (hl : l ∉ Finset.Icc 0 ⌊2 * U⌋) : w ((l : ℝ) / U) = 0 := by
  by_contra h
  obtain ⟨ha,hb⟩ := hw h
  exact hl (Finset.mem_Icc.mpr ⟨by exact_mod_cast hU.le.trans ((one_le_div hU).mp ha),
    Int.le_floor.mpr ((div_le_iff₀ hU).mp hb)⟩)


set_option maxHeartbeats 1800000 in
theorem typeii_physical_integer_pair_row (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2) (hψ : Function.support ψ ⊆ Icc 1 2)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V)
    {m s b c : ℕ} (hm : 0 < m) (hs : 0 < s) (hbc : b.Coprime c) (r : ℤ) (hr : (c : ℤ) ∣ (b : ℤ) * r - 1)
    (Z : ℤ → Finset ℤ)
    (hCut : ∀ v z : ℤ, z ∉ Z v → ψ ((m : ℝ) / M) = 0 ∨
      w₁ (((z + (m : ℤ) * ((s : ℤ) * b * r * v) : ℤ) : ℝ) / U) = 0) :
    let P := Finset.Icc 0 ⌊2 * U⌋
    let Q := Finset.Icc 0 ⌊2 * V⌋
    let J := nonzeroSignedEntries ⌊4 * V / (M * (s : ℝ))⌋₊
    (∑ l ∈ typeIIPairedIntegerRoots (m * s) b c P Q,
      if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ ((l.2 : ℝ) / V)) =
      ∑ v ∈ J, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
        let L := ((z + (m : ℤ) * ((s : ℤ) * b * r * v) : ℤ) : ℝ)
        w₁ (L / U) * ψ ((m : ℝ) / M) * w₂ ((L - (m : ℝ) * s * (v : ℝ)) / V) := by
  intro P Q J
  let F (l₁ l₂ : ℤ) := if l₁ = l₂ then 0 else w₁ ((l₁ : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ ((l₂ : ℝ) / V)
  have hS : 0 < (s : ℝ) := by exact_mod_cast hs
  have hmS := Nat.mul_pos hm hs
  have hmS' : (0 : ℤ) < (m * s : ℕ) := by exact_mod_cast hmS
  have hSet (l : ℤ × ℤ) (hl : l ∈ typeIIPairedIntegerRoots (m * s) b c P Q) (hF : F l.1 l.2 ≠ 0) :
      (l.1 - l.2) / (m * s : ℕ) ∈ J := by
    have hd := (Finset.mem_filter.mp hl).2.1
    let v := (l.1 - l.2) / (m * s : ℕ)
    have hv : v * ((m * s : ℕ) : ℤ) = l.1 - l.2 := Int.ediv_mul_cancel hd
    have hNe : l.1 ≠ l.2 := by intro he; exact hF (if_pos he)
    have hv₀ : v ≠ 0 := by intro he; rw [he, zero_mul] at hv; exact hNe (sub_eq_zero.mp hv.symm)
    have hReal : (l.2 : ℝ) = (l.1 : ℝ) + (m : ℝ) * s * ((-v : ℤ) : ℝ) := by
      have he : ((v * ((m * s : ℕ) : ℤ) : ℤ) : ℝ) = ((l.1 - l.2 : ℤ) : ℝ) := congrArg Int.cast hv
      push_cast at he ⊢
      linear_combination he
    have hNZ : w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / M) *
        w₂ (((l.1 : ℝ) + (m : ℝ) * s * ((-v : ℤ) : ℝ)) / V) ≠ 0 := by
      rw [← hReal]
      simpa only [F,if_neg hNe] using hF
    have h := typeII_physical_difference_index_le w₁ w₂ ψ h₁ h₂ hψ hM hU hUV hS (-v) hNZ
    have habs : ((v.natAbs : ℕ) : ℝ) ≤ 4 * V / (M * (s : ℝ)) :=
      by simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_neg,abs_neg] using h
    exact Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (Nat.le_floor habs),hv₀⟩
  rw [typeii_shift_root_pair_reindex hmS hbc hr P Q J F hSet]
  let K (v z : ℤ) : ℂ := F (z + ((m * s : ℕ) : ℤ) * b * r * v)
    (z + ((m * s : ℕ) : ℤ) * b * r * v - ((m * s : ℕ) : ℤ) * v)
  change (∑ i ∈ typeIIUnreducedShiftPairs (m * s) b c r P Q J, K i.1 i.2) = _
  rw [typeii_unreduced_shift_sum_rows (m * s) b c r P Q J K]
  refine Finset.sum_congr rfl fun v hv => ?_
  let u := (s : ℤ) * b * r * v
  let A (z : ℤ) := z + (m : ℤ) * u
  let B (z : ℤ) := A z - ((m * s : ℕ) : ℤ) * v
  let G (z : ℤ) := w₁ ((A z : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ ((B z : ℝ) / V)
  have hv₀ := (Finset.mem_filter.mp hv).2
  have hF (z : ℤ) : F (A z) (B z) = G z := by
    have hNe : A z ≠ B z := by
      intro h
      exact mul_ne_zero hmS'.ne' hv₀ (by unfold B at h; linarith only [h])
    exact if_neg hNe
  have hA (z : ℤ) : A z = z + ((m * s : ℕ) : ℤ) * b * r * v := by dsimp only [A,u]; push_cast; ring
  have hB (z : ℤ) : ((B z : ℤ) : ℝ) = (A z : ℝ) - (m : ℝ) * s * (v : ℝ) := by dsimp only [B]; push_cast; ring
  change _ = ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
    w₁ ((A z : ℝ) / U) * ψ ((m : ℝ) / M) * w₂ (((A z : ℝ) - (m : ℝ) * s * (v : ℝ)) / V)
  simp_rw [K, ← hA, show ∀ z, A z - ((m * s : ℕ) : ℤ) * v = B z from fun _ => rfl, hF, ← hB]
  apply typeii_sum_of_two_finite_supports
  · intro z hz hNot
    obtain ⟨_,hDiv⟩ := Finset.mem_filter.mp hz
    by_cases hp : A z ∈ P
    · have hImg : z ∈ P.image (fun l => l - ((m * s : ℕ) : ℤ) * b * r * v) :=
        Finset.mem_image.mpr ⟨A z,hp,by rw [hA]; ring⟩
      have hNotQ : B z ∉ Q := fun hq => hNot (Finset.mem_filter.mpr ⟨hImg,hq,hDiv⟩)
      unfold G
      rw [cast_integer_outside_window_zero w₂ h₂ (hU.trans_le hUV) (B z) hNotQ, mul_zero]
    · unfold G
      rw [cast_integer_outside_window_zero w₁ h₁ hU (A z) hp,zero_mul,zero_mul]
  · intro z hz hNot
    have hDiv := (Finset.mem_filter.mp hz).2.2
    have hNot' : z ∉ Z v := fun h => hNot (Finset.mem_filter.mpr ⟨h,hDiv⟩)
    rcases hCut v z hNot' with h | h
    · simp only [G,h,mul_zero,zero_mul]
    · change w₁ ((A z : ℝ) / U) = 0 at h
      simp only [G,h,zero_mul]


def typeIIPhysicalLevelCofactors (M : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2 * M⌋₊


def typeIIPhysicalLevelRootBox (M U : ℝ) (u : ℤ) : Finset ℤ :=
  let A := 2 * U + |(u : ℝ)| * (2 * M)
  Finset.Icc ⌈-A⌉ ⌊A⌋


def typeIIPhysicalLevelShifts (M V : ℝ) (q : TypeIILeftLevel) : Finset ℤ :=
  nonzeroSignedEntries ⌊4 * V / (M * ((q.t : ℝ) * q.common))⌋₊


def typeIIPhysicalLevelShiftSlope (q : TypeIILeftLevel) (v : ℤ) : ℝ :=
  -(leftLevelScale q : ℝ) * (v : ℝ)


def typeIIPhysicalLevelHaarRow (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (q : TypeIILeftLevel) (v : ℤ) : ℂ :=
  ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
    w₁ (z / U) * ψ (a / M) * w₂ ((z + a * typeIIPhysicalLevelShiftSlope q v) / V)


def typeIIPhysicalLevelRow (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (q : TypeIILeftLevel) (inverse v : ℤ) : ℂ :=
  let P := typeIIPhysicalLevelCofactors M
  let u := leftReferenceShift q inverse v
  let Z := typeIIPhysicalLevelRootBox M U u
  ∑ p ∈ typeIIPairRootBox (leftReferenceLevel q) P Z,
    let z := ((p.2 + u * (p.1 : ℤ) : ℤ) : ℝ)
    w₁ (z / U) * ψ ((p.1 : ℝ) / M) * w₂ ((z + (p.1 : ℝ) * typeIIPhysicalLevelShiftSlope q v) / V)


def typeIIPhysicalCenteredLevel (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ) (q : TypeIILeftLevel) (inverse : ℤ) : ℂ :=
  let K := leftReferenceLevel q
  let T := typeIIPhysicalLevelShifts M V q
  let m := leftReferenceLongScale M q
  let c := ((quadraticRoots K).card : ℂ) / ((realSL2FrameHaar (gamma0FrameDomain K)).toReal : ℂ)
  4 * (∑ v ∈ T, typeIIPhysicalLevelRow w₁ w₂ ψ m U V q inverse v) -
    c * (∑ v ∈ T, typeIIPhysicalLevelHaarRow w₁ w₂ ψ m U V q v)


theorem typeii_physical_level_shifts_mem {M V : ℝ} (hM : 0 < M) (hV : 0 ≤ V) {q : TypeIILeftLevel}
    (ht : 0 < q.t) (hn : 0 < q.common) {v : ℤ} (hv : v ∈ typeIIPhysicalLevelShifts M V q) :
    v ≠ 0 ∧ |(v : ℝ)| ≤ 4 * V / (M * ((q.t : ℝ) * q.common)) := by
  obtain ⟨h,hv₀⟩ := Finset.mem_filter.mp hv
  refine ⟨hv₀,?_⟩
  have ht' : 0 < (q.t : ℝ) := by exact_mod_cast ht
  have hn' : 0 < (q.common : ℝ) := by exact_mod_cast hn
  have hN := mem_bounded_signed_entries.mp h
  have hN' : ((v.natAbs : ℕ) : ℝ) ≤ (⌊4 * V / (M * ((q.t : ℝ) * q.common))⌋₊ : ℕ) := by exact_mod_cast hN
  simpa only [Nat.cast_natAbs,Int.cast_abs] using hN'.trans (Nat.floor_le (by positivity))


def typeIIPhysicalOffDiagonalLevel (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (q : TypeIILeftLevel) : ℂ :=
  let m₀ := leftReferenceLongScale M q
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * U⌋
  let Q : Finset ℤ := Finset.Icc 0 ⌊2 * V⌋
  ∑ m ∈ typeIIPhysicalLevelCofactors m₀,
    ∑ l ∈ typeIIPairedIntegerRoots (m * leftLevelScale q) q.first q.second P Q,
      if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / m₀) * w₂ ((l.2 : ℝ) / V)


theorem typeii_physical_level_normalized_scale {M : ℝ} (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hd : 0 < q.auxiliary) :
    leftReferenceLongScale M q * (leftLevelScale q : ℝ) = M * ((q.t : ℝ) * q.common) := by
  rw [left_reference_long_scale_eq M q ht hd]
  unfold leftLevelScale
  push_cast
  have ht' : (q.t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd' : (q.auxiliary : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [ht',hd']
  <;> ring


set_option maxHeartbeats 2200000 in
theorem typeii_physical_offdiagonal_level_reindex (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V) (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hn : 0 < q.common) (hd : 0 < q.auxiliary) (hbc : q.first.Coprime q.second)
    (r : ℤ) (hr : (q.second : ℤ) ∣ (q.first : ℤ) * r - 1) :
    typeIIPhysicalOffDiagonalLevel w₁ w₂ ψ M U V q =
      ∑ v ∈ typeIIPhysicalLevelShifts M V q,
        typeIIPhysicalLevelRow w₁ w₂ ψ (leftReferenceLongScale M q) U V q r v := by
  let m₀ := leftReferenceLongScale M q
  let s := leftLevelScale q
  let b := q.first
  let c := q.second
  let Y := typeIIPhysicalLevelCofactors m₀
  let T := typeIIPhysicalLevelShifts M V q
  let u v := leftReferenceShift q r v
  let Z v := typeIIPhysicalLevelRootBox m₀ U (u v)
  let f (v : ℤ) (m : ℕ) (z : ℤ) : ℂ :=
    let L := ((z + u v * (m : ℤ) : ℤ) : ℝ)
    w₁ (L / U) * ψ ((m : ℝ) / m₀) * w₂ ((L + (m : ℝ) * typeIIPhysicalLevelShiftSlope q v) / V)
  have hm₀ : 0 < m₀ := left_reference_long_scale_pos hM q
  have hs : 0 < s := by
    dsimp only [s,leftLevelScale]
    exact Nat.mul_pos (Nat.mul_pos hd hn) (pow_pos ht _)
  have hC (v z : ℤ) (m : ℕ) :
      z + (m : ℤ) * ((s : ℤ) * q.first * r * v) = z + u v * (m : ℤ) := by
    dsimp only [u,leftReferenceShift,s]
    ring
  have hSlope (v : ℤ) (m : ℕ) : (m : ℝ) * typeIIPhysicalLevelShiftSlope q v = -((m : ℝ) * s * (v : ℝ)) := by
    dsimp only [typeIIPhysicalLevelShiftSlope,s]
    ring
  have hRow (m : ℕ) (hm : m ∈ Y) :
      (∑ l ∈ typeIIPairedIntegerRoots (m * s) b c (Finset.Icc 0 ⌊2 * U⌋) (Finset.Icc 0 ⌊2 * V⌋),
        if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) / m₀) * w₂ ((l.2 : ℝ) / V)) =
        ∑ v ∈ T, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1), f v m z := by
    have hm' : 0 < m := zero_lt_one.trans_le (Finset.mem_Icc.mp hm).1
    have hCut (v z : ℤ) (hz : z ∉ Z v) : ψ ((m : ℝ) / m₀) = 0 ∨
        w₁ (((z + (m : ℤ) * ((s : ℤ) * q.first * r * v) : ℤ) : ℝ) / U) = 0 := by
      rw [hC]
      exact (typeII_physical_first_window_box w₁ ψ h₁ hψ hm₀ hU (u v)).2 m hm' z (Or.inr hz)
    have h := typeii_physical_integer_pair_row w₁ w₂ ψ h₁ h₂ hψ hm₀ hU hUV hm' hs hbc r hr Z hCut
    dsimp only at h
    rw [typeii_physical_level_normalized_scale q ht hd] at h
    refine h.trans ?_
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [f,hC,hSlope,sub_eq_add_neg]
  unfold typeIIPhysicalOffDiagonalLevel
  change (∑ m ∈ Y, _) = _
  calc
    _ = ∑ m ∈ Y, ∑ v ∈ T, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
          f v m z := Finset.sum_congr rfl hRow
    _ = ∑ v ∈ T, ∑ m ∈ Y, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1),
          f v m z := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => ?_
      let H (p : ℕ × ℤ) :=
        if (p.1 : ℤ) * (leftReferenceLevel q : ℤ) ∣ p.2 ^ 2 + 1 then f v p.1 p.2 else 0
      change (∑ m ∈ Y, ∑ z ∈ (Z v).filter (fun z => ((m * s * b * c : ℕ) : ℤ) ∣ z ^ 2 + 1), f v m z) =
        ∑ p ∈ (Y ×ˢ Z v).filter (fun p : ℕ × ℤ =>
          (p.1 : ℤ) * (leftReferenceLevel q : ℤ) ∣ p.2 ^ 2 + 1), f v p.1 p.2
      simp only [Finset.sum_filter]
      change _ = ∑ p ∈ Y ×ˢ Z v, H p
      rw [Finset.sum_product Y (Z v) H]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => ?_
      have he : ((m * s * b * c : ℕ) : ℤ) = (m : ℤ) * (leftReferenceLevel q : ℤ) := by
        dsimp only [leftReferenceLevel,s,b,c]
        push_cast
        ring
      change _ = if (m : ℤ) * (leftReferenceLevel q : ℤ) ∣ z ^ 2 + 1 then f v m z else 0
      rw [he]


def typeIIPhysicalHaarCorrelation (F G ψ : ℝ → ℂ) (M s : ℝ) : ℂ :=
  ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
    ∑' v : ℤ, if v = 0 then 0 else F z * ψ (a / M) * G (z - a * s * (v : ℝ))


theorem typeii_haar_physical_row_integrability (F G ψ : ℝ → ℂ) {M C D : ℝ}
    (hM : 0 < M) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc C D) (hψs : Function.support ψ ⊆ Icc 1 2) (u : ℝ) :
    (∀ a : ℝ, Integrable (fun z : ℝ => F z * ψ (a / M) * G (z + a * u))) ∧
    IntegrableOn (fun a : ℝ => (a⁻¹ : ℝ) • ∫ z : ℝ, F z * ψ (a / M) * G (z + a * u)) (Icc M (2 * M)) := by
  have hLocal (a : ℝ) : Integrable (fun z : ℝ => F z * ψ (a / M) * G (z + a * u)) := by
    have hC : Continuous (fun z : ℝ => F z * ψ (a / M) * G (z + a * u)) :=
      (hF.mul_const _).mul (hG.comp (continuous_id.add_const _))
    apply hC.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro z hz
    apply hFs
    intro he
    exact hz (by simp only [he,zero_mul])
  refine ⟨hLocal,?_⟩
  let H (p : ℝ × ℝ) : ℂ := (max p.1 M)⁻¹ • (F p.2 * ψ (p.1 / M) * G (p.2 + p.1 * u))
  have hCont : Continuous H :=
    ((continuous_fst.max continuous_const).inv₀ (fun p => (hM.trans_le (le_max_right _ _)).ne')).smul
      (((hF.comp continuous_snd).mul (hψ.comp (continuous_fst.div_const M))).mul
        (hG.comp (continuous_snd.add (continuous_fst.mul_const u))))
  have hSupp : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_Icc : IsCompact (Icc C D)))
    intro p hp
    have ha : p.1 / M ∈ Icc (1 : ℝ) 2 := hψs (fun hz => hp (by simp only [H,hz,mul_zero,zero_mul,smul_zero]))
    have hz : p.2 ∈ Icc C D := hFs (fun hz => hp (by simp only [H,hz,zero_mul,smul_zero]))
    exact ⟨⟨(one_le_div hM).mp ha.1,(div_le_iff₀ hM).mp ha.2⟩,hz⟩
  have hJ : Integrable H ((volume : Measure ℝ).prod volume) := hCont.integrable_of_hasCompactSupport hSupp
  refine hJ.integral_prod_left.integrableOn.congr_fun ?_ measurableSet_Icc
  intro a ha
  change (∫ z : ℝ, H (a,z)) = (a⁻¹ : ℝ) • ∫ z : ℝ, F z * ψ (a / M) * G (z + a * u)
  simp only [H,max_eq_left ha.1,integral_smul]


theorem typeii_physical_haar_cross_tsum_eq_finite (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2)
    {M U V s : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V) (hs : 0 < s) (a z : ℝ) :
    (∑' v : ℤ, if v = 0 then 0 else w₁ (z / U) * ψ (a / M) * w₂ ((z - a * s * (v : ℝ)) / V)) =
      ∑ v ∈ nonzeroSignedEntries ⌊4 * V / (M * s)⌋₊,
        w₁ (z / U) * ψ (a / M) * w₂ ((z - a * s * (v : ℝ)) / V) := by
  let T := nonzeroSignedEntries ⌊4 * V / (M * s)⌋₊
  have hZero (v : ℤ) (hv : v ∉ T) :
      (if v = 0 then 0 else w₁ (z / U) * ψ (a / M) * w₂ ((z - a * s * (v : ℝ)) / V)) = 0 := by
    by_cases hv₀ : v = 0
    · simp only [if_pos hv₀]
    rw [if_neg hv₀]
    by_contra h
    have h' : w₁ (z / U) * ψ (a / M) * w₂ ((z + a * s * ((-v : ℤ) : ℝ)) / V) ≠ 0 := by
      simpa only [Int.cast_neg,mul_neg,← sub_eq_add_neg] using h
    have hBound := typeII_physical_difference_index_le w₁ w₂ ψ h₁ h₂ hψ hM hU hUV hs (-v) h'
    have hv' : ((v.natAbs : ℕ) : ℝ) ≤ 4 * V / (M * s) := by
      simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_neg,abs_neg] using hBound
    exact hv (Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (Nat.le_floor hv'),hv₀⟩)
  rw [tsum_eq_sum (s := T) hZero]
  exact Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_filter.mp hv).2)


set_option maxHeartbeats 1700000 in
theorem typeii_physical_haar_rows_identification (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2) (h₁C : Continuous w₁) (h₂C : Continuous w₂) (hψC : Continuous ψ)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V) (q : TypeIILeftLevel)
    (ht : 0 < q.t) (hn : 0 < q.common) (hd : 0 < q.auxiliary) :
    (∑ v ∈ typeIIPhysicalLevelShifts M V q,
      typeIIPhysicalLevelHaarRow w₁ w₂ ψ (leftReferenceLongScale M q) U V q v) =
      typeIIPhysicalHaarCorrelation (fun z => w₁ (z / U)) (fun z => w₂ (z / V)) ψ
        (leftReferenceLongScale M q) (leftLevelScale q : ℝ) := by
  let m := leftReferenceLongScale M q
  let s := (leftLevelScale q : ℝ)
  let T := typeIIPhysicalLevelShifts M V q
  let F (z : ℝ) := w₁ (z / U)
  let G (z : ℝ) := w₂ (z / V)
  let f (v : ℤ) (a z : ℝ) := F z * ψ (a / m) * G (z - a * s * (v : ℝ))
  have hm : 0 < m := left_reference_long_scale_pos hM q
  have hsN : 0 < leftLevelScale q := Nat.mul_pos (Nat.mul_pos hd hn) (pow_pos ht _)
  have hs : 0 < s := by change (0 : ℝ) < (leftLevelScale q : ℝ); exact_mod_cast hsN
  have hF : Function.support F ⊆ Icc U (2 * U) := by
    intro z hz
    have h := h₁ hz
    exact ⟨(one_le_div hU).mp h.1,(div_le_iff₀ hU).mp h.2⟩
  have hInt (v : ℤ) := typeii_haar_physical_row_integrability F G ψ hm
    (h₁C.comp (continuous_id.div_const U)) (h₂C.comp (continuous_id.div_const V)) hψC hF hψ (-s * (v : ℝ))
  have hEq (v : ℤ) : (fun a z : ℝ => F z * ψ (a / m) * G (z + a * (-s * (v : ℝ)))) = f v := by
    funext a z
    unfold f
    rw [show z + a * (-s * (v : ℝ)) = z - a * s * (v : ℝ) by ring]
  have hInt' (v : ℤ) :
      (∀ a : ℝ, Integrable (f v a)) ∧
      IntegrableOn (fun a : ℝ => (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z) (Icc m (2 * m)) := by
    refine ⟨fun a => ?_, ?_⟩
    · exact (congrFun (hEq v) a) ▸ (hInt v).1 a
    · have hFun := congrArg (fun K : ℝ → ℝ → ℂ => fun a => (a⁻¹ : ℝ) • ∫ z : ℝ, K a z) (hEq v)
      rw [← hFun]
      exact (hInt v).2
  have hWindow : T = nonzeroSignedEntries ⌊4 * V / (m * s)⌋₊ := by
    unfold T typeIIPhysicalLevelShifts m s
    rw [typeii_physical_level_normalized_scale q ht hd]
  have hRow (v : ℤ) : typeIIPhysicalLevelHaarRow w₁ w₂ ψ m U V q v =
      ∫ a : ℝ in Icc m (2 * m), (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z := by
    exact congrArg (fun K : ℝ → ℝ → ℂ => ∫ a : ℝ in Icc m (2 * m), (a⁻¹ : ℝ) • ∫ z : ℝ, K a z) (hEq v)
  change (∑ v ∈ T, typeIIPhysicalLevelHaarRow w₁ w₂ ψ m U V q v) = _
  simp_rw [hRow]
  rw [← integral_finsetSum T (fun v _ => (hInt' v).2)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change (∑ v ∈ T, (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z) =
    (a⁻¹ : ℝ) • ∫ z : ℝ, ∑' v : ℤ, if v = 0 then 0 else f v a z
  rw [← Finset.smul_sum, ← integral_finsetSum T (fun v _ => (hInt' v).1 a)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (∑ v ∈ T, f v a z) = ∑' v : ℤ, if v = 0 then 0 else f v a z
  rw [hWindow]
  exact (typeii_physical_haar_cross_tsum_eq_finite w₁ w₂ ψ h₁ h₂ hψ hm hU hUV hs a z).symm


def typeIIPhysicalOffDiagonalCofactor (w₁ w₂ ψ : ℝ → ℂ) (M U V : ℝ)
    (t a b c m : ℕ) : ℂ :=
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * U⌋
  let Q : Finset ℤ := Finset.Icc 0 ⌊2 * V⌋
  ∑ l ∈ typeIIPairedIntegerRoots (m * a * t ^ 2) b c P Q,
    if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * ψ ((m : ℝ) * t / M) * w₂ ((l.2 : ℝ) / V)


set_option maxHeartbeats 1300000 in
theorem typeii_mobius_physical_offdiagonal_levels (w₁ w₂ ψ : ℝ → ℂ) {M U V : ℝ} (hM : 0 < M)
    {t a b c : ℕ} (ht : 0 < t) (h₀ : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑ m ∈ (Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊).filter (fun m => m.Coprime (a * b * c)),
      typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t a b c m) =
    ∑ d ∈ (a * b * c).divisors, (ArithmeticFunction.moebius d : ℂ) *
      typeIIPhysicalOffDiagonalLevel w₁ w₂ ψ M U V ⟨t,a,b,c,d⟩ := by
  let D := a * b * c
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos h₀ hb) hc
  rw [typeII_coprime_left_mobius_reindex hD]
  refine Finset.sum_congr rfl fun d hd => congrArg (fun z : ℂ => (ArithmeticFunction.moebius d : ℂ) * z) ?_
  let q : TypeIILeftLevel := ⟨t,a,b,c,d⟩
  let m₀ := leftReferenceLongScale M q
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hRe : m₀ = M / ((d : ℝ) * t) := left_reference_long_scale_eq M q ht hd₀
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hBound : ⌊2 * M / (t : ℝ)⌋₊ / d = ⌊2 * m₀⌋₊ := by
    rw [← Nat.floor_div_natCast,div_div,hRe]
    congr 1
    field_simp [ht₀.ne',hd'.ne'] <;> ring
  have hBox : Finset.Ioc 0 (⌊2 * M / (t : ℝ)⌋₊ / d) = typeIIPhysicalLevelCofactors m₀ := by
    rw [hBound]
    ext m
    exact ⟨fun hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2⟩,
      fun hm => Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2⟩⟩
  rw [hBox]
  unfold typeIIPhysicalOffDiagonalLevel
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold typeIIPhysicalOffDiagonalCofactor
  have hLevel : d * m * a * t ^ 2 = m * leftLevelScale q := by
    dsimp only [q,leftLevelScale]
    ring
  have hψ : ((d * m : ℕ) : ℝ) * (t : ℝ) / M = (m : ℝ) / m₀ := by
    rw [hRe]
    push_cast
    field_simp [hM.ne',ht₀.ne',hd'.ne'] <;> ring
  rw [hLevel,hψ]


abbrev TypeIIReferenceIndex := ℕ × ℕ × ℕ × ℕ × ℕ


def typeIIReferenceBaseLevel (i : TypeIIReferenceIndex) : ℕ :=
  i.1 ^ 2 * i.2.1 * i.2.2.1 * i.2.2.2.1


def typeIIReferenceLevel (i : TypeIIReferenceIndex) : ℕ :=
  typeIIReferenceBaseLevel i * i.2.2.2.2


def typeIIReferenceIndexBound (N : ℕ) (i : TypeIIReferenceIndex) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2.1 ∧ 0 < i.2.2.2.2 ∧
    i.1 * i.2.1 * i.2.2.1 ≤ 2 * N ∧ i.1 * i.2.1 * i.2.2.2.1 ≤ 2 * N ∧
    i.2.2.2.2 ∣ i.2.1 * i.2.2.1 * i.2.2.2.1


def typeIIReferenceDivisorBox (q : ℕ) : Finset TypeIIReferenceIndex :=
  q.divisors ×ˢ (q.divisors ×ˢ (q.divisors ×ˢ (q.divisors ×ˢ q.divisors)))


theorem typeII_reference_divisor_box_card (q : ℕ) :
    (typeIIReferenceDivisorBox q).card = q.divisors.card ^ 5 := by
  simp only [typeIIReferenceDivisorBox, Finset.card_product]
  ring


theorem typeII_reference_base_level_bound {N : ℕ} {i : TypeIIReferenceIndex}
    (hi : typeIIReferenceIndexBound N i) :
    0 < typeIIReferenceBaseLevel i ∧ typeIIReferenceBaseLevel i ≤ (2 * N) ^ 2 ∧
      0 < typeIIReferenceLevel i ∧ typeIIReferenceLevel i ≤ (2 * N) ^ 4 := by
  obtain ⟨ht, hn₀, hn₁, hn₂, hd, h₁, h₂, hDiv⟩ := hi
  have hQ : 0 < typeIIReferenceBaseLevel i := by unfold typeIIReferenceBaseLevel; positivity
  have hQl : typeIIReferenceBaseLevel i ≤ (2 * N) ^ 2 := by
    have h₀ : 1 ≤ i.2.1 := Nat.one_le_of_lt hn₀
    calc
      _ ≤ i.2.1 * typeIIReferenceBaseLevel i := by
        simpa only [one_mul] using Nat.mul_le_mul_right (typeIIReferenceBaseLevel i) h₀
      _ = (i.1 * i.2.1 * i.2.2.1) * (i.1 * i.2.1 * i.2.2.2.1) := by
        unfold typeIIReferenceBaseLevel
        ring
      _ ≤ (2 * N) * (2 * N) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  have hD : i.2.2.2.2 ∣ typeIIReferenceBaseLevel i := by
    have he : typeIIReferenceBaseLevel i = i.1 ^ 2 * (i.2.1 * i.2.2.1 * i.2.2.2.1) := by
      unfold typeIIReferenceBaseLevel
      ring
    rw [he]
    exact hDiv.trans (dvd_mul_left _ _)
  refine ⟨hQ, hQl, mul_pos hQ hd, ?_⟩
  calc
    _ ≤ typeIIReferenceBaseLevel i * typeIIReferenceBaseLevel i :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hQ hD)
    _ ≤ (2 * N) ^ 2 * (2 * N) ^ 2 := Nat.mul_le_mul hQl hQl
    _ = _ := by ring


theorem typeII_reference_base_level_divisor_box {N : ℕ} {i : TypeIIReferenceIndex}
    (hi : typeIIReferenceIndexBound N i) :
    i ∈ typeIIReferenceDivisorBox (typeIIReferenceBaseLevel i) := by
  have hQ : 0 < typeIIReferenceBaseLevel i := (typeII_reference_base_level_bound hi).1
  obtain ⟨ht, hn₀, hn₁, hn₂, hd, _, _, hDiv⟩ := hi
  have hDiv₁ : i.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    use i.1 * i.2.1 * i.2.2.1 * i.2.2.2.1
    ring
  have hDiv₂ : i.2.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    use i.1 ^ 2 * i.2.2.1 * i.2.2.2.1
    ring
  have hDiv₃ : i.2.2.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    use i.1 ^ 2 * i.2.1 * i.2.2.2.1
    ring
  have hDiv₄ : i.2.2.2.1 ∣ typeIIReferenceBaseLevel i := by
    unfold typeIIReferenceBaseLevel
    exact dvd_mul_left _ _
  have hDiv₅ : i.2.2.2.2 ∣ typeIIReferenceBaseLevel i := by
    have he : typeIIReferenceBaseLevel i = i.1 ^ 2 * (i.2.1 * i.2.2.1 * i.2.2.2.1) := by
      unfold typeIIReferenceBaseLevel
      ring
    rw [he]
    exact hDiv.trans (dvd_mul_left _ _)
  simp only [typeIIReferenceDivisorBox, Finset.mem_product, Nat.mem_divisors]
  exact ⟨⟨hDiv₁, hQ.ne'⟩, ⟨hDiv₂, hQ.ne'⟩, ⟨hDiv₃, hQ.ne'⟩, ⟨hDiv₄, hQ.ne'⟩, ⟨hDiv₅, hQ.ne'⟩⟩


def typeIICofactorBump (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1) * Real.smoothTransition (2 - t)


theorem typeii_cofactor_bump_properties :
    ContDiff ℝ ∞ typeIICofactorBump ∧
      Function.support typeIICofactorBump ⊆ Ioo (1 : ℝ) 2 ∧
      (∀ t, 0 ≤ typeIICofactorBump t) ∧
      (∀ t ∈ Ioo (1 : ℝ) 2, 0 < typeIICofactorBump t) := by
  have h₁ : ContDiff ℝ ∞ (fun t : ℝ => t - 1) := contDiff_id.sub contDiff_const
  have h₂ : ContDiff ℝ ∞ (fun t : ℝ => 2 - t) := contDiff_const.sub contDiff_id
  refine ⟨(Real.smoothTransition.contDiff.comp h₁).mul (Real.smoothTransition.contDiff.comp h₂),?_,?_,?_⟩
  · intro t ht
    by_contra h
    apply ht
    change Real.smoothTransition (t - 1) * Real.smoothTransition (2 - t) = 0
    rcases not_and_or.mp (show ¬ (1 < t ∧ t < 2) from h) with h₁ | h₂
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h₁)),zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h₂)),mul_zero]
  · intro t
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · intro t ht
    exact mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.1))
      (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.2))


def typeIISmoothPhysicalMoment (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    (ψ ((m : ℝ) * t / M) : ℂ) * typeIIPhysicalMomentAt T B t m b P F


def typeIIRightPairs (R : Finset ℕ) : Finset TypeIIGcdIndex :=
  typeIIGcdSplit R R


theorem typeii_sum_right_factor_pairs (R : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ R, ∑ n' ∈ R, F n n') =
      ∑ u ∈ typeIIRightPairs R, F (u.2.1 * u.1) (u.2.2 * u.1) := by
  unfold typeIIRightPairs typeIIGcdSplit
  rw [← Finset.sum_product R R (fun p : ℕ × ℕ => F p.1 p.2),
    Finset.sum_image typeii_gcd_factor_injective.injOn]
  refine Finset.sum_congr rfl fun p _ => ?_
  let i := typeIIGcdFactor p
  have h : (i.2.1 * i.1,i.2.2 * i.1) = p := typeii_gcd_factor_inverse p
  have h₁ : i.2.1 * i.1 = p.1 := congrArg Prod.fst h
  have h₂ : i.2.2 * i.1 = p.2 := congrArg Prod.snd h
  change F p.1 p.2 = F (i.2.1 * i.1) (i.2.2 * i.1)
  rw [h₁,h₂]


theorem typeii_right_pair_data {R : Finset ℕ} (hR : ∀ n ∈ R, 0 < n)
    {u : TypeIIGcdIndex} (hu : u ∈ typeIIRightPairs R) :
    0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧ u.2.1 * u.1 ∈ R ∧ u.2.2 * u.1 ∈ R ∧
      u.2.1.Coprime u.2.2 ∧ (u.2.1 * u.1).gcd (u.2.2 * u.1) = u.1 := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hn,hn'⟩ := Finset.mem_product.mp hp
  let a := p.1.gcd p.2
  let b := p.1 / a
  let c := p.2 / a
  have hb : b * a = p.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc : c * a = p.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ (hR _ hn)
  have hb₀ : 0 < b := Nat.pos_of_dvd_of_pos (hb ▸ dvd_mul_right b a) (hR _ hn)
  have hc₀ : 0 < c := Nat.pos_of_dvd_of_pos (hc ▸ dvd_mul_right c a) (hR _ hn')
  refine ⟨ha,hb₀,hc₀,hb.symm ▸ hn,hc.symm ▸ hn',Nat.coprime_div_gcd_div_gcd ha,?_⟩
  change (b * a).gcd (c * a) = a
  rw [hb,hc]


theorem typeii_coprime_right_pair_iff (m a b c : ℕ) :
    (m.Coprime (b * a) ∧ m.Coprime (c * a)) ↔ m.Coprime (a * b * c) := by
  simp only [Nat.coprime_mul_iff_right]
  tauto


theorem typeii_right_pairs_after_coprime (R : Finset ℕ) (m : ℕ) :
    typeIIRightPairs (R.filter fun n => m.Coprime n) =
      (typeIIRightPairs R).filter fun u => m.Coprime (u.1 * u.2.1 * u.2.2) := by
  ext u
  constructor
  · intro hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hp₁,hc₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hp₂,hc₂⟩ := Finset.mem_filter.mp h₂
    let i := typeIIGcdFactor p
    have h : (i.2.1 * i.1,i.2.2 * i.1) = p := typeii_gcd_factor_inverse p
    have h₁ : i.2.1 * i.1 = p.1 := congrArg Prod.fst h
    have h₂ : i.2.2 * i.1 = p.2 := congrArg Prod.snd h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_product.mpr ⟨hp₁,hp₂⟩,rfl⟩,?_⟩
    exact (typeii_coprime_right_pair_iff m i.1 i.2.1 i.2.2).mp ⟨h₁.symm ▸ hc₁,h₂.symm ▸ hc₂⟩
  · intro hu
    obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    let i := typeIIGcdFactor p
    have h := typeii_gcd_factor_inverse p
    obtain ⟨hc₁,hc₂⟩ := (typeii_coprime_right_pair_iff m i.1 i.2.1 i.2.2).mpr hc
    exact Finset.mem_image.mpr ⟨p,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp₁,congrArg Prod.fst h ▸ hc₁⟩,
        Finset.mem_filter.mpr ⟨hp₂,congrArg Prod.snd h ▸ hc₂⟩⟩,rfl⟩


def typeIIRawOffDiagonal (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
    (ψ w₁ w₂ : ℝ → ℂ) (M U V : ℝ) : ℂ :=
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * U⌋
  let Q : Finset ℤ := Finset.Icc 0 ⌊2 * V⌋
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    ∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ)) *
        (ψ ((m : ℝ) * t / M) * ∑ l ∈ typeIIPairedIntegerRoots (m * t ^ 2 * n.gcd n')
          (n / n.gcd n') (n' / n.gcd n') P Q,
            if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * w₂ ((l.2 : ℝ) / V))


def typeIIActualLevelMap (p : Σ _ : ℕ, Σ _ : TypeIIGcdIndex, ℕ) : TypeIILeftLevel :=
  ⟨p.1,p.2.1.1,p.2.1.2.1,p.2.1.2.2,p.2.2⟩


def typeIIActualLevels (T : Finset ℕ) (B : ℕ) : Finset TypeIILeftLevel :=
  ((Finset.Icc 1 B).sigma fun t => (typeIIRightPairs (typeIIAllRight T B t)).sigma
    fun u => (u.1 * u.2.1 * u.2.2).divisors).image typeIIActualLevelMap


def typeIIActualLevelCoeff (b : ℕ → ℂ) (q : TypeIILeftLevel) : ℂ :=
  b (q.first * q.common * q.t) * conj (b (q.second * q.common * q.t)) *
    (rho q.common : ℂ) * (ArithmeticFunction.moebius q.auxiliary : ℂ)


theorem typeii_actual_level_map_injective : Function.Injective typeIIActualLevelMap := by
  rintro ⟨t,⟨⟨a,b,c⟩,d⟩⟩ ⟨t',⟨⟨a',b',c'⟩,d'⟩⟩ h
  change TypeIILeftLevel.mk t a b c d = TypeIILeftLevel.mk t' a' b' c' d' at h
  cases h
  rfl


theorem typeii_offdiag_cofactor_scaled (w₁ w₂ ψ : ℝ → ℂ) {M U V : ℝ}
    (t m : ℕ) (u : TypeIIGcdIndex) :
    (ψ ((m : ℝ) * t / M) * ∑ l ∈ typeIIPairedIntegerRoots (m * u.1 * t ^ 2) u.2.1 u.2.2
      (Finset.Icc 0 ⌊2 * U⌋) (Finset.Icc 0 ⌊2 * V⌋),
      if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * w₂ ((l.2 : ℝ) / V)) =
      typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t u.1 u.2.1 u.2.2 m := by
  rw [Finset.mul_sum]
  unfold typeIIPhysicalOffDiagonalCofactor
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring


theorem typeii_raw_offdiag_by_coprime (T : Finset ℕ) (B t m : ℕ)
    (hT : ∀ n ∈ T, Squarefree n) (b : ℕ → ℂ)
    (ψ w₁ w₂ : ℝ → ℂ) (M U V : ℝ) :
    (∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ)) *
        (ψ ((m : ℝ) * t / M) * ∑ l ∈ typeIIPairedIntegerRoots (m * t ^ 2 * n.gcd n')
          (n / n.gcd n') (n' / n.gcd n') (Finset.Icc 0 ⌊2 * U⌋) (Finset.Icc 0 ⌊2 * V⌋),
            if l.1 = l.2 then 0 else w₁ ((l.1 : ℝ) / U) * w₂ ((l.2 : ℝ) / V))) =
    ∑ u ∈ (typeIIRightPairs (typeIIAllRight T B t)).filter (fun u => m.Coprime (u.1 * u.2.1 * u.2.2)),
      (b (u.2.1 * u.1 * t) * conj (b (u.2.2 * u.1 * t)) * (rho u.1 : ℂ)) *
        typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t u.1 u.2.1 u.2.2 m := by
  rw [typeii_sum_right_factor_pairs]
  unfold typeIIAllRightCoprime
  rw [typeii_right_pairs_after_coprime]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := typeii_right_pair_data (fun n hn => (typeii_all_right_data hT hn).1) (Finset.mem_filter.mp hu).1
  have ha := h.1
  rw [h.2.2.2.2.2.2, mul_comm u.2.1 u.1, mul_comm u.2.2 u.1,
    Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel_left _ ha]
  rw [← mul_comm u.2.1 u.1, ← mul_comm u.2.2 u.1]
  rw [show m * t ^ 2 * u.1 = m * u.1 * t ^ 2 by ring]
  rw [typeii_offdiag_cofactor_scaled]


set_option maxHeartbeats 2200000 in
theorem typeii_raw_offdiag_levels (T : Finset ℕ) (B : ℕ)
    (hT : ∀ n ∈ T, Squarefree n) (b : ℕ → ℂ) (ψ w₁ w₂ : ℝ → ℂ)
    {M U V : ℝ} (hM : 0 < M) :
    typeIIRawOffDiagonal T B b ψ w₁ w₂ M U V =
      ∑ q ∈ typeIIActualLevels T B, typeIIActualLevelCoeff b q * typeIIPhysicalOffDiagonalLevel w₁ w₂ ψ M U V q := by
  unfold typeIIRawOffDiagonal typeIIActualLevels
  dsimp only
  rw [Finset.sum_image typeii_actual_level_map_injective.injOn,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t ht => ?_
  let Y := Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊
  let R := typeIIAllRight T B t
  let I := typeIIRightPairs R
  let A (u : TypeIIGcdIndex) := b (u.2.1 * u.1 * t) * conj (b (u.2.2 * u.1 * t)) * (rho u.1 : ℂ)
  let f (u : TypeIIGcdIndex) (m : ℕ) := typeIIPhysicalOffDiagonalCofactor w₁ w₂ ψ M U V t u.1 u.2.1 u.2.2 m
  let C (u : TypeIIGcdIndex) := u.1 * u.2.1 * u.2.2
  rw [Finset.sum_sigma]
  calc
    _ = ∑ m ∈ Y, ∑ u ∈ I.filter (fun u => m.Coprime (C u)), A u * f u m :=
      Finset.sum_congr rfl fun m _ => typeii_raw_offdiag_by_coprime T B t m hT b ψ w₁ w₂ M U V
    _ = ∑ u ∈ I, ∑ m ∈ Y.filter (fun m => m.Coprime (C u)), A u * f u m := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨ha,hb,hc,_,_,_,_⟩ := typeii_right_pair_data
        (fun n hn => (typeii_all_right_data hT hn).1) hu
      rw [← Finset.mul_sum]
      have h := typeii_mobius_physical_offdiagonal_levels w₁ w₂ ψ (U := U) (V := V)
        hM (Finset.mem_Icc.mp ht).1 ha hb hc
      change (∑ m ∈ Y.filter _, f u m) = _ at h
      rw [h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by
        dsimp only [typeIIActualLevelCoeff,typeIIActualLevelMap,A]
        ring


theorem typeii_reference_window_real (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (z : ℝ) :
    star (referencePhysicalWindow w hX hY z) = referencePhysicalWindow w hX hY z := by
  rw [reference_physical_window_apply]
  apply Complex.ext
  · simp
  · simp only [Complex.star_def,Complex.conj_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,hw,mul_zero,
      zero_mul,add_zero,sub_zero,neg_zero]


theorem typeii_reference_haar_weight_sum (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0) (ψ : ℝ → ℂ)
    {X Y M s : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    let F := referencePhysicalWindow w hX hY
    typeIIPhysicalHaarCorrelation F F ψ M s =
      ∫ a : ℝ in Icc M (2 * M), ((a⁻¹ : ℝ) : ℂ) * ψ (a / M) *
        ∫ z : ℝ, star (F z) * ∑' v : ℤ, if v = 0 then 0 else F (z + (a * s) * (v : ℝ)) := by
  intro F
  have hPoint (a z : ℝ) :
      (∑' v : ℤ, if v = 0 then 0 else F z * ψ (a / M) * F (z - a * s * (v : ℝ))) =
      ψ (a / M) * (star (F z) * ∑' v : ℤ, if v = 0 then 0 else F (z + (a * s) * (v : ℝ))) := by
    let K (v : ℤ) := if v = 0 then 0 else F z * ψ (a / M) * F (z + (a * s) * (v : ℝ))
    have hRev : (∑' v : ℤ, K (-v)) = ∑' v : ℤ, K v := (Equiv.neg ℤ).tsum_eq K
    calc
      _ = ∑' v : ℤ, K (-v) := by
        refine tsum_congr fun v => ?_
        simp only [K,neg_eq_zero,Int.cast_neg,mul_neg,sub_eq_add_neg]
      _ = ∑' v : ℤ, K v := hRev
      _ = _ := by
        have hK (v : ℤ) :
            K v = (ψ (a / M) * star (F z)) * (if v = 0 then 0 else F (z + (a * s) * (v : ℝ))) := by
          have hF : star (F z) = F z := typeii_reference_window_real w hw hX hY z
          unfold K
          rw [hF]
          split_ifs <;> ring
        simp only [hK,tsum_mul_left,mul_assoc]
  unfold typeIIPhysicalHaarCorrelation
  refine setIntegral_congr_fun measurableSet_Icc fun a _ => ?_
  simp only [Algebra.smul_def]
  change ((a⁻¹ : ℝ) : ℂ) * (∫ z : ℝ, ∑' v : ℤ,
      if v = 0 then 0 else F z * ψ (a / M) * F (z - a * s * (v : ℝ))) = _
  have hInner : (∫ z : ℝ, ∑' v : ℤ,
      if v = 0 then 0 else F z * ψ (a / M) * F (z - a * s * (v : ℝ))) =
        ∫ z : ℝ, ψ (a / M) * (star (F z) * ∑' v : ℤ, if v = 0 then 0 else F (z + a * s * (v : ℝ))) :=
    integral_congr_ae (Filter.Eventually.of_forall (hPoint a))
  rw [hInner, integral_const_mul]
  ring


theorem typeii_reference_haar_correlation_le (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, (w t).im = 0) (ψ : ℝ → ℂ)
    {X Y M s A : ℝ} (hX : 0 < X) (hY : X ≤ Y) (hM : 0 < M) (hs : 0 < s) (hA : 0 ≤ A)
    (hψ : ∀ t ∈ Icc (1 : ℝ) 2, ‖ψ t‖ ≤ A) :
    let F := referencePhysicalWindow w hX (hX.trans_le hY)
    ‖typeIIPhysicalHaarCorrelation F F ψ M s‖ ≤
      A * ((4 * schwartzFourierInverseSquareConstant w + 2 * SchwartzMap.seminorm ℂ 0 0 w) *
        (2 * X * ∫ u : ℝ, ‖w u‖)) := by
  intro F
  rw [typeii_reference_haar_weight_sum w hw ψ (s := s) (M := M) hX (hX.trans_le hY)]
  exact reference_physical_weighted_haar_le w ψ hX hY hM hs hA hψ


def typeIIHaarRow (F G ψ : ℝ → ℂ) (M s : ℝ) (v : ℤ) : ℂ :=
  ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ,
    F z * ψ (a / M) * G (z - a * s * (v : ℝ))


theorem typeii_haar_row_integrable (F G ψ : ℝ → ℂ) {M C D s : ℝ} (hM : 0 < M)
    (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc C D) (hψs : Function.support ψ ⊆ Icc 1 2) (v : ℤ) :
    (∀ a : ℝ, Integrable (fun z : ℝ => F z * ψ (a / M) * G (z - a * s * (v : ℝ)))) ∧
    IntegrableOn (fun a : ℝ => (a⁻¹ : ℝ) • ∫ z : ℝ,
      F z * ψ (a / M) * G (z - a * s * (v : ℝ))) (Icc M (2 * M)) := by
  simpa only [sub_eq_add_neg, mul_neg, neg_mul, mul_assoc] using
    typeii_haar_physical_row_integrability F G ψ hM hF hG hψ hFs hψs (-s * (v : ℝ))


theorem typeii_haar_correlation_eq_rows (F G ψ : ℝ → ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    typeIIPhysicalHaarCorrelation F G ψ M s =
      ∑ v ∈ nonzeroSignedEntries ⌊D / (M * s)⌋₊, typeIIHaarRow F G ψ M s v := by
  let V := nonzeroSignedEntries ⌊D / (M * s)⌋₊
  let f (v : ℤ) (a z : ℝ) := F z * ψ (a / M) * G (z - a * s * (v : ℝ))
  have hInt (v : ℤ) := typeii_haar_row_integrable F G ψ hM hF hG hψ hFs hψs (s := s) v
  unfold typeIIPhysicalHaarCorrelation typeIIHaarRow
  change _ = ∑ v ∈ V, ∫ a : ℝ in Icc M (2 * M), (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z
  rw [← integral_finsetSum V (fun v _ => (hInt v).2)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change _ = ∑ v ∈ V, (a⁻¹ : ℝ) • ∫ z : ℝ, f v a z
  rw [← Finset.smul_sum, ← integral_finsetSum V (fun v _ => (hInt v).1 a)]
  apply congrArg (fun z : ℂ => (a⁻¹ : ℝ) • z)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hCut (v : ℤ) (hv : v ∉ V) : (if v = 0 then 0 else f v a z) = 0 := by
    by_cases hv₀ : v = 0
    · simp only [if_pos hv₀]
    rw [if_neg hv₀]
    by_contra hh
    have h : F z * ψ (a / M) * G (z - a * s * (v : ℝ)) ≠ 0 := hh
    obtain ⟨h',hGz⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hFz,hψa⟩ := mul_ne_zero_iff.mp h'
    obtain ⟨hF₁,hF₂⟩ := hFs hFz
    obtain ⟨hG₁,hG₂⟩ := hGs hGz
    have ha := (one_le_div hM).mp (hψs hψa).1
    have hDist : |a * s * (v : ℝ)| ≤ D := abs_le.mpr
      ⟨by linarith only [hF₁,hG₂],by linarith only [hF₂,hG₁]⟩
    have hAS := mul_le_mul_of_nonneg_right ha hs.le
    have hPos := mul_pos hM hs
    have hV : |(v : ℝ)| ≤ D / (M * s) := by
      apply (le_div_iff₀ hPos).2
      rw [abs_mul, abs_of_nonneg (le_trans hPos.le hAS)] at hDist
      rw [mul_comm |(v : ℝ)| (M * s)]
      exact (mul_le_mul_of_nonneg_right hAS (abs_nonneg _)).trans hDist
    exact hv (Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr
      (Nat.le_floor (by simpa only [Nat.cast_natAbs,Int.cast_abs] using hV)),hv₀⟩)
  change (∑' v : ℤ, if v = 0 then 0 else f v a z) = ∑ v ∈ V, f v a z
  rw [tsum_eq_sum (s := V) hCut]
  exact Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_filter.mp hv).2)


theorem typeii_haar_row_swap (F G ψ : ℝ → ℂ) (M s : ℝ) (v : ℤ) :
    typeIIHaarRow F G ψ M s v = typeIIHaarRow G F ψ M s (-v) := by
  unfold typeIIHaarRow
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  apply congrArg (fun z : ℂ => (a⁻¹ : ℝ) • z)
  let u := a * s * (v : ℝ)
  let f (z : ℝ) := F z * ψ (a / M) * G (z - u)
  calc
    _ = ∫ z : ℝ, f z := rfl
    _ = ∫ z : ℝ, f (z + u) := (integral_add_right_eq_self f u).symm
    _ = _ := by
      have he (z : ℝ) : z - a * s * ((-v : ℤ) : ℝ) = z + u := by simp [u,sub_eq_add_neg]
      simp only [f,add_sub_cancel_right,he]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)


theorem typeii_haar_correlation_swap (F G ψ : ℝ → ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    typeIIPhysicalHaarCorrelation F G ψ M s = typeIIPhysicalHaarCorrelation G F ψ M s := by
  rw [typeii_haar_correlation_eq_rows F G ψ hM hs hF hG hψ hFs hGs hψs,
    typeii_haar_correlation_eq_rows G F ψ hM hs hG hF hψ hGs hFs hψs]
  simp_rw [typeii_haar_row_swap F G ψ]
  let V := nonzeroSignedEntries ⌊D / (M * s)⌋₊
  change (∑ v ∈ V, typeIIHaarRow G F ψ M s (-v)) = ∑ v ∈ V, typeIIHaarRow G F ψ M s v
  have hNeg (v : ℤ) : -v ∈ V ↔ v ∈ V := by
    simp only [V, nonzeroSignedEntries,Finset.mem_filter, mem_bounded_signed_entries,
      Int.natAbs_neg]
    exact and_congr_right (fun _ => neg_ne_zero)
  refine Finset.sum_bij (fun v _ => -v) (fun v hv => (hNeg v).mpr hv) ?_ ?_ (fun _ _ => rfl)
  · intro v hv w hw he
    exact neg_injective he
  · intro v hv
    exact ⟨-v,(hNeg v).mpr hv,neg_neg v⟩


theorem typeii_haar_row_sub_left (F F' G ψ : ℝ → ℂ) (c : ℂ) {M s D : ℝ}
    (hM : 0 < M) (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hF's : Function.support F' ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) (v : ℤ) :
    typeIIHaarRow (fun z => F z - c * F' z) G ψ M s v =
      typeIIHaarRow F G ψ M s v - c * typeIIHaarRow F' G ψ M s v := by
  let f (a z : ℝ) := F z * ψ (a / M) * G (z - a * s * (v : ℝ))
  let g (a z : ℝ) := F' z * ψ (a / M) * G (z - a * s * (v : ℝ))
  have hf := typeii_haar_row_integrable F G ψ hM hF hG hψ hFs hψs (s := s) v
  have hg := typeii_haar_row_integrable F' G ψ hM hF' hG hψ hF's hψs (s := s) v
  have h (a : ℝ) : (a⁻¹ : ℝ) • ∫ z : ℝ, (F z - c * F' z) * ψ (a / M) * G (z - a * s * (v : ℝ)) =
      (a⁻¹ : ℝ) • (∫ z : ℝ, f a z) - c * ((a⁻¹ : ℝ) • ∫ z : ℝ, g a z) := by
    have hFG (z : ℝ) :
        (F z - c * F' z) * ψ (a / M) * G (z - a * s * (v : ℝ)) = f a z - c * g a z := by
      unfold f g
      ring
    simp only [hFG]
    rw [integral_sub (hf.1 a) ((hg.1 a).const_mul c),integral_const_mul]
    simp only [Algebra.smul_def]
    ring
  unfold typeIIHaarRow
  simp only [h]
  rw [integral_sub hf.2 (hg.2.const_mul c), integral_const_mul] <;> rfl


theorem typeii_haar_correlation_sub_left (F F' G ψ : ℝ → ℂ) (c : ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hψ : Continuous ψ) (hFs : Function.support F ⊆ Icc 0 D) (hF's : Function.support F' ⊆ Icc 0 D)
    (hGs : Function.support G ⊆ Icc 0 D) (hψs : Function.support ψ ⊆ Icc 1 2) :
    typeIIPhysicalHaarCorrelation (fun z => F z - c * F' z) G ψ M s =
      typeIIPhysicalHaarCorrelation F G ψ M s - c * typeIIPhysicalHaarCorrelation F' G ψ M s := by
  have hH : Function.support (fun z => F z - c * F' z) ⊆ Icc 0 D := by
    intro z hz
    by_contra h
    have ha : F z = 0 := by by_contra hh; exact h (hFs hh)
    have hb : F' z = 0 := by by_contra hh; exact h (hF's hh)
    exact hz (by simp only [ha,hb,mul_zero,sub_zero])
  have hCont : Continuous (fun z => F z - c * F' z) := hF.sub (continuous_const.mul hF')
  rw [typeii_haar_correlation_eq_rows (fun z => F z - c * F' z) G ψ hM hs hCont hG hψ hH hGs hψs,
    typeii_haar_correlation_eq_rows F G ψ hM hs hF hG hψ hFs hGs hψs,
    typeii_haar_correlation_eq_rows F' G ψ hM hs hF' hG hψ hF's hGs hψs]
  simp_rw [typeii_haar_row_sub_left F F' G ψ c hM hF hF' hG hψ hFs hF's hψs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]


theorem typeii_haar_correlation_difference (F G ψ : ℝ → ℂ) (c : ℂ) {M s D : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hF : Continuous F) (hG : Continuous G) (hψ : Continuous ψ)
    (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    let H (z : ℝ) := F z - c * G z
    typeIIPhysicalHaarCorrelation H H ψ M s =
      typeIIPhysicalHaarCorrelation F F ψ M s - 2 * c * typeIIPhysicalHaarCorrelation F G ψ M s +
        c ^ 2 * typeIIPhysicalHaarCorrelation G G ψ M s := by
  intro H
  have hHC : Continuous H := hF.sub (hG.const_mul c)
  have hH : Function.support H ⊆ Icc 0 D := by
    intro z hz
    by_contra h
    have ha : F z = 0 := by by_contra hh; exact h (hFs hh)
    have hb : G z = 0 := by by_contra hh; exact h (hGs hh)
    exact hz (by simp only [H,ha,hb,mul_zero,sub_zero])
  rw [typeii_haar_correlation_sub_left F G H ψ c hM hs hF hG hHC hψ hFs hGs hH hψs,
    typeii_haar_correlation_swap F H ψ hM hs hF hHC hψ hFs hH hψs,
    typeii_haar_correlation_swap G H ψ hM hs hG hHC hψ hGs hH hψs,
    typeii_haar_correlation_sub_left F G F ψ c hM hs hF hG hF hψ hFs hGs hFs hψs,
    typeii_haar_correlation_sub_left F G G ψ c hM hs hF hG hG hψ hFs hGs hGs hψs,
    typeii_haar_correlation_swap G F ψ hM hs hG hF hψ hGs hFs hψs]
  ring


def typeIILeftReferenceIndex (q : TypeIILeftLevel) : TypeIIReferenceIndex :=
  (q.t,q.common,q.first,q.second,q.auxiliary)


theorem typeii_left_reference_index_injective : Function.Injective typeIILeftReferenceIndex := by
  rintro ⟨t,n,b,c,d⟩ ⟨t',n',b',c',d'⟩ h
  simp only [typeIILeftReferenceIndex,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl


theorem typeii_left_reference_level_eq (q : TypeIILeftLevel) :
    leftReferenceLevel q = typeIIReferenceLevel (typeIILeftReferenceIndex q) := by
  unfold leftReferenceLevel leftLevelScale typeIIReferenceLevel typeIIReferenceBaseLevel typeIILeftReferenceIndex
  dsimp only
  ring


set_option maxHeartbeats 1300000 in
theorem typeii_actual_right_reference_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x N : ℝ), 1 ≤ N → N ≤ x → ∀ (I : Finset TypeIILeftLevel),
      (∀ q ∈ I, typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q)) →
      (∑ q ∈ I, finitePointReferenceEnergy (leftReferenceLevel q) (1 + N ^ 2)
        (quadraticRoots (leftReferenceLevel q)) (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)) ≤
        C * x ^ ε * N ^ 2 := by
  obtain ⟨K,hK,hCount⟩ := typeII_right_heegner_reference_uniform_power hε
    (show 0 < (5761 : ℝ) by norm_num)
  let C := dyadicEnvelopeCoefficient * K * (2 : ℝ) ^ (2 + ε)
  have h0 := dyadic_envelope_coefficient_pos
  refine ⟨C,by unfold C; positivity,?_⟩
  intro x N hN hNx I hI
  let J := I.image typeIILeftReferenceIndex
  let n := ⌈N⌉₊
  let R := 1 + N ^ 2
  let Z := ⌈1440 * R ^ 2⌉₊
  have hN₀ := zero_lt_one.trans_le hN
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have h' : N ≤ (n : ℝ) := Nat.le_ceil _
    rw [h,Nat.cast_zero] at h'
    exact hN₀.not_ge h'
  have hnU : (n : ℝ) ≤ 2 * N := by
    have h := Nat.ceil_lt_add_one hN₀.le
    change (n : ℝ) < N + 1 at h
    linarith only [h,hN]
  have hnL : N ≤ (n : ℝ) := Nat.le_ceil _
  have hR : 1 ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have hZ₁ : 1440 * R ^ 2 ≤ (Z : ℝ) := Nat.le_ceil _
  have hZ : 0 < Z := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero] at hZ₁
    exact (show 0 < 1440 * R ^ 2 from by have := zero_lt_one.trans_le hR; positivity).not_ge hZ₁
  have hZA : (Z : ℝ) ≤ 5761 * (n : ℝ) ^ 4 := by
    have hN₂ : 1 ≤ N ^ (2 : ℕ) := one_le_pow₀ hN
    have hR' : R ≤ 2 * N ^ 2 := by dsimp only [R]; linarith only [hN₂]
    have hSq := pow_le_pow_left₀ (zero_le_one.trans hR) hR' 2
    have hN₄ : 1 ≤ N ^ (4 : ℕ) := one_le_pow₀ hN
    have hZ' := Nat.ceil_lt_add_one (show 0 ≤ 1440 * R ^ 2 by positivity)
    have h := mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ) ≤ 1440)
    have hNN := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN₀.le hnL 4) (by norm_num : (0 : ℝ) ≤ 5761)
    change (Z : ℝ) < 1440 * R ^ 2 + 1 at hZ'
    nlinarith only [hZ',h,hN₄,hNN]
  let F (g : SL2Z) := dyadicReferenceSmoothEnvelope R (realHeegnerMatrix g) / dyadicEnvelopeCoefficient
  obtain ⟨A,hNF,hF⟩ := finite_root_reference_normalized_support hR hZ₁
  have hJ (i : TypeIIReferenceIndex) (hi : i ∈ J) : typeIIReferenceIndexBound n i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact hI q hq
  have hMain := hCount n Z hn hZ hZA J hJ F A hNF hF
  rw [Finset.sum_image typeii_left_reference_index_injective.injOn] at hMain
  simp_rw [finite_root_reference_normalized_energy, typeii_left_reference_level_eq, ← Finset.mul_sum]
  have hx₁ := hN.trans hNx
  calc
    _ ≤ dyadicEnvelopeCoefficient * (K * (n : ℝ) ^ (2 + ε)) := mul_le_mul_of_nonneg_left hMain h0.le
    _ ≤ dyadicEnvelopeCoefficient * (K * (2 * N) ^ (2 + ε)) := by gcongr
    _ = C * N ^ (2 : ℕ) * N ^ ε := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN₀.le, Real.rpow_add hN₀,Real.rpow_two]
      unfold C
      ring
    _ ≤ C * x ^ ε * N ^ 2 := by
      calc
        _ ≤ C * N ^ (2 : ℕ) * x ^ ε := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hN₀.le hNx hε.le) (by unfold C; positivity)
        _ = _ := by ring


theorem typeii_actual_level_data {T : Finset ℕ} {B : ℕ} {N : ℝ}
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) {q : TypeIILeftLevel}
    (hq : q ∈ typeIIActualLevels T B) :
    typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q) ∧
      q.first * q.common * q.t ∈ T ∧ q.second * q.common * q.t ∈ T ∧
      ((q.t * q.common * q.first : ℕ) : ℝ) ≤ 2 * N ∧
      ((q.t * q.common * q.second : ℕ) : ℝ) ≤ 2 * N ∧ q.first.Coprime q.second := by
  obtain ⟨⟨t,⟨u,d⟩⟩,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ht,hu⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hu,hd⟩ := Finset.mem_sigma.mp hu
  let S := typeIIAllRight T B t
  have h := typeii_right_pair_data (R := S) (fun n hn => (typeii_all_right_data
    (fun i hi => (hT i hi).1) hn).1) hu
  obtain ⟨ha,hb,hc,h₁,h₂,hbc,_⟩ := h
  have h₁T := (typeii_all_right_data (fun i hi => (hT i hi).1) h₁).2.2.1
  have h₂T := (typeii_all_right_data (fun i hi => (hT i hi).1) h₂).2.2.1
  dsimp only [typeIIActualLevelMap,typeIILeftReferenceIndex,typeIIReferenceIndexBound]
  have h₁' : ((t * u.1 * u.2.1 : ℕ) : ℝ) ≤ 2 * N := by
    rw [show t * u.1 * u.2.1 = u.2.1 * u.1 * t by ring]
    exact (hT _ h₁T).2
  have h₂' : ((t * u.1 * u.2.2 : ℕ) : ℝ) ≤ 2 * N := by
    rw [show t * u.1 * u.2.2 = u.2.2 * u.1 * t by ring]
    exact (hT _ h₂T).2
  have hCeil : (2 * N : ℝ) ≤ (↑(2 * ⌈N⌉₊) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil N) (by norm_num)
  exact ⟨⟨(Finset.mem_Icc.mp ht).1,ha,hb,hc,Nat.pos_of_mem_divisors hd,
    by exact_mod_cast h₁'.trans hCeil,by exact_mod_cast h₂'.trans hCeil,(Nat.mem_divisors.mp hd).1⟩,
    h₁T,h₂T,h₁',h₂',hbc⟩


theorem typeii_actual_inverse_exists {u v : ℕ} (h : u.Coprime v) :
    ∃ r : ℤ, (v : ℤ) ∣ (u : ℤ) * r - 1 := by
  obtain ⟨r,s,hs⟩ := h.isCoprime
  exact ⟨r,-s,by linarith only [hs]⟩


theorem typeii_actual_level_coeff_bound {T : Finset ℕ} {B : ℕ} {N : ℝ}
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N)
    (b : ℕ → ℂ) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1) {q : TypeIILeftLevel} (hq : q ∈ typeIIActualLevels T B) :
    ‖typeIIActualLevelCoeff b q‖ ≤ (rho q.common : ℝ) := by
  obtain ⟨_,h₁,h₂,_,_,_⟩ := typeii_actual_level_data hT hq
  have hμ : ‖(ArithmeticFunction.moebius q.auxiliary : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast,← Int.cast_abs,← Int.cast_one]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q.auxiliary)
  unfold typeIIActualLevelCoeff
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  have h := mul_le_mul (hb _ h₁) (hb _ h₂) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  calc
    _ ≤ ((1 * 1) * (rho q.common : ℝ)) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hμ (norm_nonneg _) (by positivity)
    _ = _ := by ring


theorem typeii_left_reference_level_bounds {q : TypeIILeftLevel} {N : ℕ}
    (hq : typeIIReferenceIndexBound N (typeIILeftReferenceIndex q)) :
    q.t ≤ 2 * N ∧ q.common ≤ 2 * N ∧ q.auxiliary ≤ (2 * N) ^ 2 ∧
      q.common * q.first * q.second ≤ (2 * N) ^ 2 ∧ leftLevelScale q ≤ (2 * N) ^ 4 := by
  have hQ := typeII_reference_base_level_bound hq
  obtain ⟨ht,hn,hb,hc,hd,hL,_,hDiv⟩ := hq
  change 0 < q.t at ht
  change 0 < q.common at hn
  change 0 < q.first at hb
  change 0 < q.second at hc
  change q.t * q.common * q.first ≤ 2 * N at hL
  change 0 < q.auxiliary at hd
  change q.auxiliary ∣ q.common * q.first * q.second at hDiv
  have hP : q.common * q.first * q.second ≤ (2 * N) ^ 2 := by
    refine le_trans ?_ hQ.2.1
    unfold typeIIReferenceBaseLevel typeIILeftReferenceIndex
    dsimp only
    have ht₂ : 1 ≤ q.t ^ 2 := one_le_pow₀ (Nat.succ_le_of_lt ht)
    have h := Nat.mul_le_mul_right (q.common * q.first * q.second) ht₂
    simpa only [one_mul, mul_assoc] using h
  have hS : leftLevelScale q ≤ leftReferenceLevel q := by
    unfold leftReferenceLevel
    exact (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hc)
  exact ⟨(Nat.le_mul_of_pos_right _ hn).trans ((Nat.le_mul_of_pos_right _ hb).trans hL),
    (Nat.le_mul_of_pos_left _ ht).trans ((Nat.le_mul_of_pos_right _ hb).trans hL),
    (Nat.le_of_dvd (by positivity) hDiv).trans hP,hP,
    hS.trans ((typeii_left_reference_level_eq q).symm ▸ hQ.2.2.2)⟩


set_option maxHeartbeats 3500000 in
theorem typeii_actual_left_reference_dyadic_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N U V K : ℝ},
      ∀ (hM : 1 ≤ M) (hN : 1 ≤ N) (hMU : M ≤ U), U ≤ V → N ≤ x → V ≤ x ^ (3 : ℕ) →
      1 ≤ K → V ≤ K * M * N → V ≤ M * N ^ 2 →
      ∀ (A : Finset TypeIILeftLevel) (L : TypeIILeftLevel → Finset ℤ) (u : TypeIILeftLevel → ℤ),
      (∀ q ∈ A, typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q) ∧
        ((q.t * q.common * q.first : ℕ) : ℝ) ≤ 2 * N ∧
        ((q.t * q.common * q.second : ℕ) : ℝ) ≤ 2 * N ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 ∧
        ∀ v ∈ L q, v ≠ 0 ∧ |(v : ℝ)| ≤ 4 * V / (M * ((q.t : ℝ) * q.common))) →
      (∑ q ∈ A, finitePointReferenceEnergy (leftReferenceLevel q) (1 + M * N ^ 2 / V) (L q)
        (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
          (left_reference_long_scale_pos (zero_lt_one.trans_le hM) q) (zero_lt_one.trans_le (hM.trans hMU))
          (leftReferenceShift q (u q) v)) (fun _ => 1)) ≤
        C * x ^ ε * (K ^ 2 * (V / M * N ^ 2)) := by
  let δ := ε / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A₀,hA₀,hBox⟩ := typeii_left_reference_box_power hδ (show (1 : ℝ) ≤ 30 by norm_num)
  let Q := (3200 : ℝ) * 1000 ^ (4 : ℕ)
  refine ⟨A₀ * Q,mul_pos hA₀ (by unfold Q; positivity),?_⟩
  filter_upwards [eventually_ge_atTop (162 : ℝ),
    dyadic_left_energy_cell_count_absorption (show (0 : ℝ) < 8 by norm_num) hδ] with x hx hLog
  intro M N U V K hM hN hMU hUV hNx hVx hK hV hVN A L u hA
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 162).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hM₀ := zero_lt_one.trans_le hM
  have hU := hM.trans hMU
  have hU₀ := zero_lt_one.trans_le hU
  have hV₀ := hU₀.trans_le hUV
  have hN₀ := zero_lt_one.trans_le hN
  let n := ⌈N⌉₊
  let Smax := (2 * n) ^ (4 : ℕ)
  let H := ⌊x ^ (30 : ℕ)⌋₊
  let Z₁ := 1 + M * N ^ 2 / V
  have hZ : Z₁ ∈ Icc (1 : ℝ) (x ^ (3 : ℕ)) := by
    have h := typeii_mixed_auxiliary_scales ((by norm_num : (2 : ℝ) ≤ 162).trans hx) hM₀ hN hMU hUV hVx hNx
    refine ⟨h.2.1,?_⟩
    have hMN : M * N ^ 2 / V ≤ N ^ 2 := (div_le_iff₀ hV₀).2 (by
      rw [mul_comm (N ^ 2) V]; exact mul_le_mul_of_nonneg_right (hMU.trans hUV) (sq_nonneg _))
    have hNx₂ := pow_le_pow_left₀ hN₀.le hNx 2
    have hX₂ := one_le_pow₀ hx₁ (n := 2)
    have hX₃ := mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 162).trans hx) (sq_nonneg x)
    dsimp only [Z₁]
    nlinarith only [hMN,hNx₂,hX₂,hX₃]
  have hn : (n : ℝ) ≤ 2 * N := by
    have h := Nat.ceil_lt_add_one hN₀.le
    change (n : ℝ) < N + 1 at h
    linarith only [h,hN]
  have hSmax : (Smax : ℝ) ≤ x ^ (8 : ℕ) := by
    have h₂ : (2 * (n : ℝ)) ≤ x ^ (2 : ℕ) := by
      have h := mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 162).trans hx) hx₀.le
      linarith only [h,hn,hNx]
    simp only [Smax,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by positivity) h₂ 4).trans_eq (by ring)
  have hTop : (Smax : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast (Nat.le_floor (hSmax.trans (pow_le_pow_right₀ hx₁ (by decide))) : Smax ≤ H)
  have hn₁ : 1 ≤ n := by exact_mod_cast (hN.trans (Nat.le_ceil N))
  have hPoly : ((2 * n : ℕ) : ℝ) ≤ x ^ (3 : ℕ) ∧ (((2 * n) ^ 2 : ℕ) : ℝ) ≤ x ^ (3 : ℕ) := by
    have h₂ : 2 * (n : ℝ) ≤ 4 * x := by linarith only [hn,hNx]
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * n by positivity) h₂ 2
    have h₃ := mul_le_mul_of_nonneg_right ((by norm_num : (16 : ℝ) ≤ 162).trans hx) (sq_nonneg x)
    have h₄ : x ≤ x ^ (2 : ℕ) := by nlinarith only [mul_le_mul_of_nonneg_right hx₁ hx₀.le]
    constructor <;> push_cast <;> nlinarith only [h,h₂,h₃,h₄,sq_nonneg x]
  let E (q : TypeIILeftLevel) := finitePointReferenceEnergy (leftReferenceLevel q) Z₁ (L q)
    (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
      (left_reference_long_scale_pos hM₀ q) hU₀ (leftReferenceShift q (u q) v)) (fun _ => 1)
  let G := A₀ * x ^ δ * (Q * (K ^ 2 * (V / M * N ^ 2)))
  have hG : 0 ≤ G := by unfold G Q; positivity
  have hCell (j : ℕ × ℕ × ℕ) : (∑ q ∈ A.filter (fun q => leftLevelDyadicCell q = j), E q) ≤ G := by
    let S := A.filter (fun q => leftLevelDyadicCell q = j)
    by_cases hS : S = ∅
    · change (∑ q ∈ S, E q) ≤ G
      rw [hS,Finset.sum_empty]
      exact hG
    let Ta : ℕ := 2 ^ j.1
    let Na : ℕ := 2 ^ j.2.1
    let Da : ℕ := 2 ^ j.2.2
    let T : ℝ := Ta
    let N₀ : ℝ := Na
    let D : ℝ := Da
    let W := ⌊4 * V / (M * (T * N₀))⌋₊
    let B := nonzeroSignedEntries W
    let P := ⌊2 * N / (T * N₀)⌋₊
    have hT : 1 ≤ T := by unfold T Ta; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := j.1))
    have hN₀' : 1 ≤ N₀ := by unfold N₀ Na; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := j.2.1))
    have hD : 1 ≤ D := by unfold D Da; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := j.2.2))
    have hDyad (q : TypeIILeftLevel) (hq : q ∈ S) :
        (q.t : ℝ) ∈ Icc T (2 * T) ∧ (q.common : ℝ) ∈ Icc N₀ (2 * N₀) ∧ (q.auxiliary : ℝ) ∈ Icc D (2 * D) := by
      obtain ⟨hqA,hj⟩ := Finset.mem_filter.mp hq
      obtain ⟨ht,hn,_,_,hd,_⟩ := (hA q hqA).1
      have h₁ := congrArg Prod.fst hj
      have h₂ := congrArg (fun c : ℕ × ℕ × ℕ => c.2.1) hj
      have h₃ := congrArg (fun c : ℕ × ℕ × ℕ => c.2.2) hj
      change Nat.log 2 q.t = j.1 at h₁
      change Nat.log 2 q.common = j.2.1 at h₂
      change Nat.log 2 q.auxiliary = j.2.2 at h₃
      change 0 < q.t at ht
      change 0 < q.common at hn
      change 0 < q.auxiliary at hd
      exact ⟨by simpa only [T,Ta,h₁] using natural_log_dyadic_cell ht,
        by simpa only [N₀,Na,h₂] using natural_log_dyadic_cell hn,
        by simpa only [D,Da,h₃] using natural_log_dyadic_cell hd⟩
    obtain ⟨q₀,hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hQ₀ := typeii_left_reference_level_bounds (hA q₀ (Finset.mem_filter.mp hq₀).1).1
    have hTP : T ∈ Icc (1 : ℝ) (x ^ (3 : ℕ)) := ⟨hT,(hDyad _ hq₀).1.1.trans
      ((by exact_mod_cast hQ₀.1 : (q₀.t : ℝ) ≤ ((2 * n : ℕ) : ℝ)).trans hPoly.1)⟩
    have hDP : D ∈ Icc (1 : ℝ) (x ^ (3 : ℕ)) := ⟨hD,(hDyad _ hq₀).2.2.1.trans
      ((by exact_mod_cast hQ₀.2.2.1 : (q₀.auxiliary : ℝ) ≤ (((2 * n) ^ 2 : ℕ) : ℝ)).trans hPoly.2)⟩
    obtain ⟨hH, hBounds, hHx, hBx, hWx, hEx⟩ := typeii_left_box_polynomial_budget hx hM hMU hUV hVx
      hTP hDP hN₀' hZ Smax hSmax
    have hTT := zero_lt_one.trans_le hT
    have hNN := zero_lt_one.trans_le hN₀'
    have hDD := zero_lt_one.trans_le hD
    have hFloor : (P : ℝ) ≤ 2 * N / (T * N₀) := Nat.floor_le (by positivity)
    have hL (q : TypeIILeftLevel) (hq : q ∈ S) : L q ⊆ B := by
      intro v hv
      have h := (hA q (Finset.mem_filter.mp hq).1).2.2.2.2.2 v hv
      have hDen := mul_le_mul (hDyad q hq).1.1 (hDyad q hq).2.1.1 hNN.le (Nat.cast_nonneg _)
      have hBound := h.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hDen hM₀.le))
      refine Finset.mem_filter.mpr ⟨mem_bounded_signed_entries.mpr (Nat.le_floor ?_),h.1⟩
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hBound
    have hBar (v : ℤ) (hv : v ∈ B) : v.natAbs ≤ W := mem_bounded_signed_entries.mp (Finset.mem_filter.mp hv).1
    have hSupport  (q : TypeIILeftLevel) (hq : q ∈ S) : (q.t : ℝ) ∈ Icc T (2 * T) ∧
        (q.auxiliary : ℝ) ∈ Icc D (2 * D) ∧ q.t ∈ Finset.Icc 1 (2 * Ta) ∧ q.common ∈ Finset.Icc 1 (2 * Na) ∧
        q.first ∈ Finset.Icc 1 P ∧ q.second ∈ Finset.Icc 1 P ∧ leftAuxiliaryDivides q ∧
        leftLevelScale q ≤ Smax ∧ q.common * q.first * q.second ≤ H ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 := by
      obtain ⟨hI,h₁,h₂,hcop,hInv,_⟩ := hA q (Finset.mem_filter.mp hq).1
      have hReference := typeii_left_reference_level_bounds hI
      obtain ⟨ht,hn,hb,hc,hd,_,_,hDiv⟩ := hI
      obtain ⟨hT',hN',hD'⟩ := hDyad q hq
      have hDen := mul_le_mul hT'.1 hN'.1 hNN.le (Nat.cast_nonneg _)
      have hBound (p : ℕ) (hp : ((q.t * q.common * p : ℕ) : ℝ) ≤ 2 * N) : p ≤ P := by
        apply Nat.le_floor
        apply (le_div_iff₀ (mul_pos hTT hNN)).2
        rw [mul_comm]
        push_cast at hp
        exact (mul_le_mul_of_nonneg_right hDen (Nat.cast_nonneg p)).trans hp
      obtain ⟨_,_,_,hP,hS⟩ := hReference
      have hNH : (2 * n) ^ 2 ≤ H :=
        (pow_le_pow_right₀ (show 1 ≤ 2 * n by omega) (by decide : (2 : ℕ) ≤ 4)).trans (by exact_mod_cast hTop)
      have hTcast : (q.t : ℝ) ≤ 2 * (Ta : ℝ) := hT'.2
      have hNcast : (q.common : ℝ) ≤ 2 * (Na : ℝ) := hN'.2
      exact ⟨hT',hD',Finset.mem_Icc.mpr ⟨ht, by exact_mod_cast hTcast⟩,
        Finset.mem_Icc.mpr ⟨hn,by exact_mod_cast hNcast⟩,
        Finset.mem_Icc.mpr ⟨hb,hBound _ h₁⟩,Finset.mem_Icc.mpr ⟨hc,hBound _ h₂⟩,
        ⟨hd,hDiv⟩,hS,hP.trans hNH,hcop,hInv⟩
    have hPowThirty : x ^ (30 : ℝ) = x ^ (30 : ℕ) := Real.rpow_natCast x 30
    have hMain := hBox x hx₁ S B W (2 * Ta) (2 * Na) P P Smax H hM₀ hU hZ.1 hT hD L u hBar hL hSupport
      hH hBounds (by rw [hPowThirty]; exact hHx) (by rw [hPowThirty]; exact hBx)
      (by rw [hPowThirty]; exact hWx) (by rw [hPowThirty]; exact hEx)
    let R := M / (D * T * U)
    have hR : 0 < R := div_pos hM₀ (by positivity)
    have hR₁ : R ≤ 1 := (div_le_one (by positivity)).2 (hMU.trans
      (le_mul_of_one_le_left hU₀.le (one_le_mul_of_one_le_of_one_le hD hT)))
    have hZmax : 6 * (leftReferenceDyadicCut Z₁ : ℝ) + 1 ≤ 1000 * Z₁ := by
      have hZ₀ : 0 ≤ Z₁ := zero_le_one.trans hZ.1
      have hh := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161) hZ₀)
      change (leftReferenceDyadicCut Z₁ : ℝ) < 161 * Z₁ + 1 at hh
      linarith only [hh,hZ.1]
    have hLmax : (B.card : ℝ) ≤ 1000 * (10 * (V / M) / (T * N₀)) := by
      have hW : (W : ℝ) ≤ 4 * V / (M * (T * N₀)) := Nat.floor_le (by positivity)
      rw [card_nonzero_signed_entries,Nat.cast_mul,Nat.cast_ofNat]
      have he : 2 * (4 * V / (M * (T * N₀))) = 8 * (V / M) / (T * N₀) := by ring
      have h := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 2)
      rw [he] at h
      refine h.trans ?_
      let t := (V / M) / (T * N₀)
      have ht : 0 ≤ t := by dsimp [t]; positivity
      calc
        _ = 8 * t := by dsimp [t]; ring
        _ ≤ 10000 * t := mul_le_mul_of_nonneg_right (by norm_num) ht
        _ = _ := by dsimp [t]; ring
    have hSkew : M / (2 * T * U) ≤ D * R := by
      have hEq : D * R = M / (T * U) := by unfold R; field_simp [hDD.ne',hTT.ne',hU₀.ne']
      rw [hEq]
      apply div_le_div_of_nonneg_left hM₀.le (by positivity)
      linarith only [show (0 : ℝ) ≤ T * U by positivity]
    have hBudget := typeii_mixed_left_dyadic_budget hM₀ hN hMU hUV hK hV hVN hT hN₀'
      (show (0 : ℝ) ≤ ((2 * Ta : ℕ) : ℝ) from Nat.cast_nonneg _)
      (show (0 : ℝ) ≤ ((2 * Na : ℕ) : ℝ) from Nat.cast_nonneg _)
      (Nat.cast_nonneg P) (Nat.cast_nonneg P) (Nat.cast_nonneg B.card)
      (show 0 ≤ 6 * (leftReferenceDyadicCut Z₁ : ℝ) + 1 by positivity) hD hR hR₁ (by norm_num : (1 : ℝ) ≤ 1000)
      (by push_cast; unfold T; linarith only [Nat.cast_nonneg (α := ℝ) Ta])
      (by push_cast; unfold N₀; linarith only [Nat.cast_nonneg (α := ℝ) Na])
      hFloor hFloor hLmax hZmax hSkew
    change (∑ q ∈ S, E q) ≤ G
    refine hMain.trans ?_
    have hBudget' := mul_le_mul_of_nonneg_left hBudget (mul_nonneg hA₀.le (Real.rpow_nonneg hx₀.le δ))
    simpa only [G, Q, R, add_assoc, mul_assoc] using hBudget'
  have hTotal := left_level_energy_sum_dyadic E Smax (S := A) (fun q hq => by
    have h := typeii_left_reference_level_bounds (hA q hq).1
    have h₂ : (2 * n) ^ 2 ≤ Smax := pow_le_pow_right₀ (show 1 ≤ 2 * n by omega) (by decide)
    have h₁ : 2 * n ≤ (2 * n) ^ 2 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ 2 * n by omega) (show (1 : ℕ) ≤ 2 by decide))
    exact ⟨h.1.trans (h₁.trans h₂),h.2.1.trans (h₁.trans h₂),h.2.2.1.trans h₂⟩) hCell
  have hPowEight : x ^ (8 : ℝ) = x ^ (8 : ℕ) := Real.rpow_natCast x 8
  have hLog := hLog Smax (by rw [hPowEight]; exact hSmax)
  refine hTotal.trans ((mul_le_mul_of_nonneg_right hLog hG).trans_eq ?_)
  unfold G
  rw [show ε = δ + δ by unfold δ; ring, Real.rpow_add hx₀]
  ring


theorem typeii_diagonal_divisor_weight_bound {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ I : Finset TypeIIReferenceIndex, I ⊆ typeIIReferenceDivisorBox (n ^ 2 + 1) →
      ∀ a : TypeIIReferenceIndex → ℂ,
      (∀ i ∈ I, ‖a i‖ ≤ A * ((n ^ 2 + 1 : ℕ).divisors.card : ℝ)) →
      (∑ i ∈ I, ‖a i‖) ≤ C * ((n : ℝ) ^ 2 + 1) ^ (δ / 2) := by
  let e := δ / 12
  have he : 0 < e := by unfold e; positivity
  obtain ⟨K,hK,hDiv⟩ := divisor_count_le_rpow he
  refine ⟨A * K ^ 6,by positivity,?_⟩
  intro n I hI a ha
  let N := n ^ 2 + 1
  let D := (N.divisors.card : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hCard : (I.card : ℝ) ≤ D ^ (5 : ℕ) := by
    have h := Finset.card_le_card hI
    change I.card ≤ (typeIIReferenceDivisorBox N).card at h
    rw [typeII_reference_divisor_box_card] at h
    change (I.card : ℝ) ≤ (N.divisors.card : ℝ) ^ (5 : ℕ)
    exact_mod_cast h
  calc
    _ ≤ (I.card : ℝ) * (A * D) := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum ha)
    _ ≤ D ^ 5 * (A * D) := mul_le_mul_of_nonneg_right hCard (mul_nonneg hA hD)
    _ = A * D ^ (6 : ℕ) := by ring
    _ ≤ A * (K * (N : ℝ) ^ e) ^ (6 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD (hDiv N hN) _) hA
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hN₀.le,Nat.cast_ofNat,show e * 6 = δ / 2 by unfold e; ring]
      simp only [N,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      ring


theorem typeii_actual_centered_diagonal_bound (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (S : Finset ℕ)
      (T : ℕ → Finset TypeIIReferenceIndex) (a : ℕ → TypeIIReferenceIndex → ℂ),
      (∀ n ∈ S, T n ⊆ typeIIReferenceDivisorBox (n ^ 2 + 1)) →
      (∀ n ∈ S, ∀ i ∈ T n, ‖a n i‖ ≤ A * ((n ^ 2 + 1 : ℕ).divisors.card : ℝ)) →
      let F := referencePhysicalWindow w (zero_lt_one.trans_le hX) ((zero_lt_one.trans_le hX).trans_le hXY)
      ‖∑ n ∈ S, ∑ i ∈ T n, a n i * F (n : ℝ) * conj (F (n : ℝ))‖ ≤ C * X ^ (1 + δ) := by
  obtain ⟨D,hD,hDiv⟩ := typeii_diagonal_divisor_weight_bound hA hδ
  let B := SchwartzMap.seminorm ℂ 0 0 w
  let C := 12 * D * B ^ 2 * (5 : ℝ) ^ (δ / 2)
  refine ⟨C,by unfold C B; positivity,?_⟩
  intro X Y hX hXY S T a hT ha F
  let d (n : ℕ) := ∑ i ∈ if n ∈ S then T n else ∅, ‖a n i‖
  have hd (n : ℕ) : 0 ≤ d n ∧ d n ≤ D * ((n : ℝ) ^ 2 + 1) ^ (δ / 2) := by
    refine ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
    by_cases h : n ∈ S
    · simpa only [d,if_pos h] using hDiv n (T n) (hT n h) (a n) (ha n h)
    · simp only [d,if_neg h,Finset.sum_empty]
      positivity
  have hTerm (n : ℕ) (hn : n ∈ S) :
      (∑ i ∈ T n, ‖a n i * F (n : ℝ) * conj (F (n : ℝ))‖) = d n * ‖F (n : ℝ)‖ ^ 2 := by
    simp only [norm_mul, RCLike.norm_conj, d, if_pos hn, pow_two, mul_assoc, Finset.sum_mul]
  have hCut (u : ℝ) (hu : w u ≠ 0) : u ≤ 2 := (hw hu).2
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans_eq (hTerm n hn))).trans ?_
  have eq (n : ℕ) : F (n : ℝ) = w ((n : ℝ) / X) - (X / Y) • w ((n : ℝ) / Y) := by
    exact reference_physical_window_apply w _ _ _
  simp_rw [eq]
  exact typeII_centered_window_diagonal_bound S d w hX hXY hD (by unfold B; positivity) hδ.le hδ₁ hd
    (SchwartzMap.norm_le_seminorm ℂ w) hCut


def typeIIIntegerDiagonal (a n n' : ℕ) (P : Finset ℤ) (F : ℤ → ℂ) : ℂ :=
  ∑ l ∈ P.filter (fun l => (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)),
    F l * conj (F l)


def typeIIIntegerOffDiagonal (a n n' : ℕ) (P Q : Finset ℤ) (F G : ℤ → ℂ) : ℂ :=
  let d := n.gcd n'
  ∑ l ∈ typeIIPairedIntegerRoots (a * d) (n / d) (n' / d) P Q,
    if l.1 = l.2 then 0 else F l.1 * conj (G l.2)


theorem typeii_integer_offdiag_double_sum (a n n' : ℕ) (P Q : Finset ℤ) (F G : ℤ → ℂ) :
    typeIIIntegerOffDiagonal a n n' P Q F G =
      ∑ l ∈ P, ∑ l' ∈ Q, if l ≠ l' ∧ ((a * n.gcd n' : ℕ) : ℤ) ∣ l - l' ∧
        (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1)
      then F l * conj (G l') else 0 := by
  let d := n.gcd n'
  let q := a * d
  have hn : q * (n / d) = a * n := by
    dsimp only [q]
    rw [mul_assoc]
    exact congrArg (a * ·) (Nat.mul_div_cancel' (Nat.gcd_dvd_left n n'))
  have hn' : q * (n' / d) = a * n' := by
    dsimp only [q]
    rw [mul_assoc]
    exact congrArg (a * ·) (Nat.mul_div_cancel' (Nat.gcd_dvd_right n n'))
  unfold typeIIIntegerOffDiagonal
  change (∑ l ∈ typeIIPairedIntegerRoots q (n / d) (n' / d) P Q,
    if l.1 = l.2 then 0 else F l.1 * conj (G l.2)) = _
  unfold typeIIPairedIntegerRoots
  simp only [Finset.sum_filter,hn,hn']
  let f (p : ℤ × ℤ) : ℂ :=
    if (q : ℤ) ∣ p.1 - p.2 ∧ (((a * n : ℕ) : ℤ) ∣ p.1 ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ p.2 ^ 2 + 1)
    then if p.1 = p.2 then 0 else F p.1 * conj (G p.2) else 0
  change (∑ p ∈ P ×ˢ Q, f p) = _
  rw [Finset.sum_product P Q f]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  unfold f
  by_cases h : l = l' <;> simp [h,q,d]


theorem typeii_integer_cross_pair_split (a n n' : ℕ) (P : Finset ℤ) (F : ℤ → ℂ) :
    typeIIIntegerCrossPair a n n' P P F F =
      typeIIIntegerDiagonal a n n' P F + typeIIIntegerOffDiagonal a n n' P P F F := by
  unfold typeIIIntegerCrossPair typeIIIntegerDiagonal
  rw [typeii_integer_offdiag_double_sum,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  let f (l' : ℤ) : ℂ := if ((a * n.gcd n' : ℕ) : ℤ) ∣ l - l' ∧ (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧
    (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1) then F l * conj (F l') else 0
  have hEq : (∑ l' ∈ P, if l = l' then f l' else 0) = f l := by
    rw [Finset.sum_eq_single l (fun k _ h => if_neg (Ne.symm h)) (fun h => (h hl).elim), if_pos rfl]
  have hDiag : f l = if (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)
      then F l * conj (F l) else 0 := by simp [f]
  rw [← hDiag,← hEq,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l' _ => by by_cases h : l = l' <;> simp [h,f])


def typeIISmoothedPhysicalDiagonal (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    ∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      ((ψ ((m : ℝ) * t / M) : ℂ) * (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ))) *
        typeIIIntegerDiagonal (m * t ^ 2) n n' P F


def typeIISmoothedPhysicalOffDiagonal (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F G : ℤ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊,
    ∑ n ∈ typeIIAllRightCoprime T B t m, ∑ n' ∈ typeIIAllRightCoprime T B t m,
      ((ψ ((m : ℝ) * t / M) : ℂ) * (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ))) *
        typeIIIntegerOffDiagonal (m * t ^ 2) n n' P P F G


theorem typeii_smoothed_physical_moment_split (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) :
    typeIISmoothPhysicalMoment T B ψ M b P F =
      typeIISmoothedPhysicalDiagonal T B ψ M b P F + typeIISmoothedPhysicalOffDiagonal T B ψ M b P F F := by
  unfold typeIISmoothPhysicalMoment typeIIPhysicalMomentAt
    typeIISmoothedPhysicalDiagonal typeIISmoothedPhysicalOffDiagonal
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_cross_pair_split]
  ring


theorem typeii_integer_offdiag_truncate (a n n' : ℕ) {P P' Q Q' : Finset ℤ}
    (hP : P ⊆ P') (hQ : Q ⊆ Q') (F G : ℤ → ℂ)
    (hF : ∀ l ∈ P', l ∉ P → F l = 0) (hG : ∀ l ∈ Q', l ∉ Q → G l = 0) :
    typeIIIntegerOffDiagonal a n n' P' Q' F G = typeIIIntegerOffDiagonal a n n' P Q F G := by
  unfold typeIIIntegerOffDiagonal typeIIPairedIntegerRoots
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.product_subset_product hP hQ))
    (fun ⟨l,l'⟩ h hh => ?_)).symm
  obtain ⟨hPQ,hRoot⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hl'⟩ := Finset.mem_product.mp hPQ
  by_cases hL : l ∈ P
  · have hR : l' ∉ Q := fun hR => hh (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL,hR⟩,hRoot⟩)
    simp [hG l' hl' hR]
  · simp [hF l hl hL]


theorem typeii_scaled_weight_outside_window (w : ℝ → ℂ)
    (hSupp : Function.support w ⊆ Icc 1 2) {U : ℝ} (hU : 0 < U) {l : ℤ}
    (hl : l ∉ Finset.Icc 0 ⌊2 * U⌋) : w ((l : ℝ) / U) = 0 := by
  by_contra h
  obtain ⟨hl₁,hl₂⟩ := hSupp h
  have hl₀ : (0 : ℤ) ≤ l := by exact_mod_cast hU.le.trans ((one_le_div hU).mp hl₁)
  exact hl (Finset.mem_Icc.mpr ⟨hl₀,Int.le_floor.mpr ((div_le_iff₀ hU).mp hl₂)⟩)


theorem typeii_smoothed_offdiag_eq_raw (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (w₁ w₂ : ℝ → ℂ) {U V R : ℝ}
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (h₂R : ∀ z, (w₂ z).im = 0) (hU : 0 < U) (hV : 0 < V) (hUR : U ≤ R) (hVR : V ≤ R) :
    typeIISmoothedPhysicalOffDiagonal T B ψ M b (Finset.Icc 0 ⌊2 * R⌋)
      (fun l => w₁ ((l : ℝ) / U)) (fun l => w₂ ((l : ℝ) / V)) =
      typeIIRawOffDiagonal T B b (fun z => (ψ z : ℂ)) w₁ w₂ M U V := by
  unfold typeIISmoothedPhysicalOffDiagonal typeIIRawOffDiagonal
  dsimp only
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_offdiag_truncate
    (hP := Finset.Icc_subset_Icc_right (Int.floor_mono (by linarith only [hUR])))
    (hQ := Finset.Icc_subset_Icc_right (Int.floor_mono (by linarith only [hVR])))
    (hF := fun l _ hl => typeii_scaled_weight_outside_window w₁ h₁ hU hl)
    (hG := fun l _ hl => typeii_scaled_weight_outside_window w₂ h₂ hV hl)]
  have hConj (z : ℝ) : conj (w₂ z) = w₂ z := by
    apply Complex.ext
    · exact Complex.conj_re _
    · simp only [Complex.conj_im,h₂R,neg_zero]
  unfold typeIIIntegerOffDiagonal
  simp only [hConj]
  ring


theorem typeii_integer_offdiag_sub_left (a n n' : ℕ) (P Q : Finset ℤ)
    (F F' G : ℤ → ℂ) (c : ℂ) :
    typeIIIntegerOffDiagonal a n n' P Q (fun l => F l - c * F' l) G =
      typeIIIntegerOffDiagonal a n n' P Q F G - c * typeIIIntegerOffDiagonal a n n' P Q F' G := by
  unfold typeIIIntegerOffDiagonal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ => by split_ifs <;> ring)


theorem typeii_smoothed_offdiag_sub_left (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F F' G : ℤ → ℂ) (c : ℂ) :
    typeIISmoothedPhysicalOffDiagonal T B ψ M b P (fun l => F l - c * F' l) G =
      typeIISmoothedPhysicalOffDiagonal T B ψ M b P F G -
        c * typeIISmoothedPhysicalOffDiagonal T B ψ M b P F' G := by
  unfold typeIISmoothedPhysicalOffDiagonal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_offdiag_sub_left]
  ring


theorem typeii_integer_offdiag_swap (a n n' : ℕ) (P Q : Finset ℤ) (F G : ℤ → ℂ) :
    typeIIIntegerOffDiagonal a n' n Q P G F = conj (typeIIIntegerOffDiagonal a n n' P Q F G) := by
  rw [typeii_integer_offdiag_double_sum, typeii_integer_offdiag_double_sum, map_sum (starRingEnd ℂ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun l' _ => ?_
  have h : (l' ≠ l ∧ ((a * n'.gcd n : ℕ) : ℤ) ∣ l' - l ∧
      (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1) ∧ (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1)) ↔
      (l ≠ l' ∧ ((a * n.gcd n' : ℕ) : ℤ) ∣ l - l' ∧
      (((a * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((a * n' : ℕ) : ℤ) ∣ l' ^ 2 + 1)) := by
    have hNe : l' ≠ l ↔ l ≠ l' := ne_comm
    rw [Nat.gcd_comm n' n, show l' - l = -(l - l') by ring, dvd_neg, hNe]
    tauto
  simp only [h]
  split_ifs <;> simp [map_mul,mul_comm]


theorem typeii_smoothed_offdiag_swap (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F G : ℤ → ℂ) :
    typeIISmoothedPhysicalOffDiagonal T B ψ M b P G F =
      conj (typeIISmoothedPhysicalOffDiagonal T B ψ M b P F G) := by
  unfold typeIISmoothedPhysicalOffDiagonal
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum (starRingEnd ℂ),Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [typeii_integer_offdiag_swap, Nat.gcd_comm n' n]
  simp only [map_mul,map_natCast,starRingEnd_apply,star_star]
  rw [show star ((ψ ((m : ℝ) * t / M) : ℝ) : ℂ) = (ψ ((m : ℝ) * t / M) : ℂ) from
    Complex.conj_ofReal _]
  ring


theorem typeii_smoothed_offdiag_difference_re (T : Finset ℕ) (B : ℕ) (ψ : ℝ → ℝ) (M : ℝ)
    (b : ℕ → ℂ) (P : Finset ℤ) (F G : ℤ → ℂ) (c : ℝ) :
    let H (l : ℤ) := F l - (c : ℂ) * G l
    let V := typeIISmoothedPhysicalOffDiagonal T B ψ M b P
    (V H H).re = (V F F).re - 2 * c * (V F G).re + c ^ 2 * (V G G).re := by
  intro H V
  have hSub (K : ℤ → ℂ) : V H K = V F K - (c : ℂ) * V G K :=
    typeii_smoothed_offdiag_sub_left T B ψ M b P F G K c
  have hSwap (K K' : ℤ → ℂ) : V K' K = conj (V K K') :=
    typeii_smoothed_offdiag_swap T B ψ M b P K K'
  have hRe (K K' : ℤ → ℂ) : (V K' K).re = (V K K').re := by
    rw [hSwap, Complex.conj_re]
  rw [hSub H]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hRe H F, hRe H G, hSub F, hSub G]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hRe F G]
  ring


def typeIILevelHaarCoeff (q : TypeIILeftLevel) : ℂ :=
  ((quadraticRoots (leftReferenceLevel q)).card : ℂ) /
    ((realSL2FrameHaar (gamma0FrameDomain (leftReferenceLevel q))).toReal : ℂ)


def typeIIActualHaarProjection (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
    (ψ : ℝ → ℂ) (M : ℝ) (F G : ℝ → ℂ) : ℂ :=
  ∑ q ∈ typeIIActualLevels T B, typeIIActualLevelCoeff b q * typeIILevelHaarCoeff q *
    typeIIPhysicalHaarCorrelation F G ψ (leftReferenceLongScale M q) (leftLevelScale q : ℝ)


theorem typeii_actual_level_coeff_small {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ x : ℝ in atTop, ∀ {N : ℝ}, N ≤ x → ∀ (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ),
      (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) →
      (∀ n ∈ T, ‖b n‖ ≤ 1) →
      ∀ q ∈ typeIIActualLevels T B, ‖typeIIActualLevelCoeff b q‖ ≤ x ^ (ν / 256) := by
  let e := ν / 512
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C,hC,hDiv⟩ := divisor_count_le_rpow he
  have hBig := (tendsto_rpow_atTop he).eventually_ge_atTop (C * (2 : ℝ) ^ e)
  filter_upwards [eventually_ge_atTop (1 : ℝ),hBig] with x hx hBig
  intro N hNx T B b hT hb q hq
  obtain ⟨hI,_,_,hN,_,_⟩ := typeii_actual_level_data hT hq
  have hc : 0 < q.common := hI.2.1
  have hn : q.common ≤ q.t * q.common * q.first :=
    (Nat.le_mul_of_pos_left _ hI.1).trans (Nat.le_mul_of_pos_right _ hI.2.2.1)
  have hcR : (q.common : ℝ) ≤ 2 * x := (by exact_mod_cast hn :
    (q.common : ℝ) ≤ (↑(q.t * q.common * q.first : ℕ) : ℝ)).trans
    (hN.trans (mul_le_mul_of_nonneg_left hNx (by norm_num)))
  have hx₀ := zero_lt_one.trans_le hx
  calc
    _ ≤ (rho q.common : ℝ) := typeii_actual_level_coeff_bound hT b hb hq
    _ ≤ (q.common.divisors.card : ℝ) := by exact_mod_cast rho_le_divisor_count q.common
    _ ≤ C * (q.common : ℝ) ^ e := hDiv q.common hc
    _ ≤ C * (2 * x) ^ e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcR he.le) hC.le
    _ = (C * (2 : ℝ) ^ e) * x ^ e := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le,mul_assoc]
    _ ≤ x ^ e * x ^ e := mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; unfold e; ring


theorem typeii_offdiag_centered_level_sum (T : Finset ℕ) (B : ℕ) {N : ℝ}
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) (b : ℕ → ℂ) (w₁ w₂ ψ : ℝ → ℂ)
    (h₁ : Function.support w₁ ⊆ Icc 1 2) (h₂ : Function.support w₂ ⊆ Icc 1 2)
    (hψ : Function.support ψ ⊆ Icc 1 2) (h₁C : Continuous w₁) (h₂C : Continuous w₂) (hψC : Continuous ψ)
    {M U V : ℝ} (hM : 0 < M) (hU : 0 < U) (hUV : U ≤ V)
    (u : TypeIILeftLevel → ℤ)
    (hu : ∀ q ∈ typeIIActualLevels T B, (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1) :
    4 * typeIIRawOffDiagonal T B b ψ w₁ w₂ M U V -
      typeIIActualHaarProjection T B b ψ M (fun z => w₁ (z / U)) (fun z => w₂ (z / V)) =
      ∑ q ∈ typeIIActualLevels T B, typeIIActualLevelCoeff b q *
        typeIIPhysicalCenteredLevel w₁ w₂ ψ M U V q (u q) := by
  rw [typeii_raw_offdiag_levels T B (fun n hn => (hT n hn).1) b ψ w₁ w₂ hM]
  unfold typeIIActualHaarProjection
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hQ,_,_,_,_,hcop⟩ := typeii_actual_level_data hT hq
  have ht : 0 < q.t := hQ.1
  have ha : 0 < q.common := hQ.2.1
  have hd : 0 < q.auxiliary := hQ.2.2.2.2.1
  rw [typeii_physical_offdiagonal_level_reindex w₁ w₂ ψ h₁ h₂ hψ hM hU hUV q ht ha hd hcop (u q) (hu q hq),
    ← typeii_physical_haar_rows_identification w₁ w₂ ψ h₁ h₂ hψ h₁C h₂C hψC hM hU hUV q ht ha hd]
  unfold typeIIPhysicalCenteredLevel typeIILevelHaarCoeff
  ring


theorem typeii_actual_level_reciprocal (N : ℕ) (A : Finset TypeIILeftLevel)
    (hA : ∀ q ∈ A, typeIIReferenceIndexBound N (typeIILeftReferenceIndex q)) :
    (∑ q ∈ A, (1 : ℝ) / (leftReferenceLevel q : ℝ)) ≤
      (1 + Real.log (((2 * N) ^ 4 : ℕ) : ℝ)) ^ (5 : ℕ) := by
  let K := (2 * N) ^ (4 : ℕ)
  let S := Finset.Icc 1 K
  let T := S ×ˢ (S ×ˢ (S ×ˢ (S ×ˢ S)))
  let w (i : TypeIIReferenceIndex) : ℝ := (1 / (i.1 : ℝ)) *
    (1 / (i.2.1 : ℝ)) * (1 / (i.2.2.1 : ℝ)) * (1 / (i.2.2.2.1 : ℝ)) * (1 / (i.2.2.2.2 : ℝ))
  have hBox : A.image typeIILeftReferenceIndex ⊆ T := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    let j := typeIILeftReferenceIndex q
    have hj := hA q hq
    have hBase := typeII_reference_base_level_bound hj
    have hK : typeIIReferenceBaseLevel j ≤ K := hBase.2.1.trans (by
      unfold K
      have h₂ : 1 ≤ 2 * N :=
        (Nat.mul_pos (Nat.mul_pos hj.1 hj.2.1) hj.2.2.1).trans_le hj.2.2.2.2.2.1
      exact pow_le_pow_right₀ h₂ (by decide))
    have hDiv := typeII_reference_base_level_divisor_box hj
    have hS (d : ℕ) (hd : d ∈ (typeIIReferenceBaseLevel j).divisors) : d ∈ S :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hBase.1 (Nat.dvd_of_mem_divisors hd)).trans hK⟩
    change j ∈ T
    simp only [typeIIReferenceDivisorBox,Finset.mem_product] at hDiv
    exact Finset.mem_product.mpr ⟨hS _ hDiv.1,Finset.mem_product.mpr ⟨hS _ hDiv.2.1,
      Finset.mem_product.mpr ⟨hS _ hDiv.2.2.1,Finset.mem_product.mpr ⟨hS _ hDiv.2.2.2.1,hS _ hDiv.2.2.2.2⟩⟩⟩⟩
  have hPoint (q : TypeIILeftLevel) (hq : q ∈ A) :
      (1 : ℝ) / (leftReferenceLevel q : ℝ) ≤ w (typeIILeftReferenceIndex q) := by
    have hI := hA q hq
    have ht : (1 : ℝ) ≤ q.t := by exact_mod_cast hI.1
    have hA₀ : (0 : ℝ) < q.common := by exact_mod_cast hI.2.1
    have hB₀ : (0 : ℝ) < q.first := by exact_mod_cast hI.2.2.1
    have hC₀ : (0 : ℝ) < q.second := by exact_mod_cast hI.2.2.2.1
    have hD₀ : (0 : ℝ) < q.auxiliary := by exact_mod_cast hI.2.2.2.2.1
    let P := (q.t : ℝ) * q.common * q.first * q.second * q.auxiliary
    have hP : 0 < P := by unfold P; positivity
    have hL : (leftReferenceLevel q : ℝ) = (q.t : ℝ) * P := by
      unfold leftReferenceLevel leftLevelScale P
      push_cast
      ring
    have h := mul_le_mul_of_nonneg_right ht hP.le
    rw [one_mul,← hL] at h
    calc
      _ ≤ 1 / P := one_div_le_one_div_of_le hP h
      _ = _ := by
        unfold P w typeIILeftReferenceIndex
        dsimp only
        field_simp [(zero_lt_one.trans_le ht).ne',hA₀.ne',hB₀.ne',hC₀.ne',hD₀.ne'] <;> ring
  have hSum : (∑ i ∈ T, w i) = (∑ n ∈ S, (1 : ℝ) / n) ^ (5 : ℕ) := by
    unfold T w
    simp only [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  calc
    _ ≤ ∑ q ∈ A, w (typeIILeftReferenceIndex q) := Finset.sum_le_sum hPoint
    _ = ∑ i ∈ A.image typeIILeftReferenceIndex, w i :=
      (Finset.sum_image typeii_left_reference_index_injective.injOn).symm
    _ ≤ ∑ i ∈ T, w i := Finset.sum_le_sum_of_subset_of_nonneg hBox (fun i _ _ => by unfold w; positivity)
    _ = _ := hSum
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
      (harmonic_real_sum_le K) _


set_option maxHeartbeats 2000000 in
theorem typeii_actual_haar_power (w : 𝓢(ℝ, ℂ)) (hw : ∀ z, (w z).im = 0)
    (ψ : ℝ → ℂ) {A ν : ℝ} (hA : 0 ≤ A) (hψ : ∀ t ∈ Icc (1 : ℝ) 2, ‖ψ t‖ ≤ A) (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N Y : ℝ} (hM : 0 < M) (hN : 1 ≤ N) (hNx : N ≤ x)
      (hx : 0 < x) (hXY : x ≤ Y) (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
      (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1),
      let F := referencePhysicalWindow w hx (hx.trans_le hXY)
      ‖typeIIActualHaarProjection T B b ψ M F F‖ ≤ C * x ^ (1 + ν / 8) := by
  let e := ν / 512
  have he : 0 < e := by unfold e; positivity
  obtain ⟨D,hD,hDiv⟩ := divisor_count_le_rpow he
  let H := 2 * A * (4 * schwartzFourierInverseSquareConstant w + 2 * SchwartzMap.seminorm ℂ 0 0 w) *
    ∫ z : ℝ, ‖w z‖
  have hH : 0 ≤ H := by unfold H schwartzFourierInverseSquareConstant; positivity
  let R := 1 + 4 * (4 : ℝ) ^ e / e
  let C := 32 * H * D * (4 : ℝ) ^ (4 * e) * R ^ 5
  have hC : 0 ≤ C := by unfold C R; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),typeii_actual_level_coeff_small hν] with x hx hCoeff
  intro M N Y hM hN hNx hx₀ hXY T B b hT hb F
  let J := typeIIActualLevels T B
  let K := (2 * ⌈N⌉₊) ^ (4 : ℕ)
  have hI (q : TypeIILeftLevel) (hq : q ∈ J) := (typeii_actual_level_data hT hq).1
  have hCeil : (⌈N⌉₊ : ℝ) ≤ 2 * x := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N from zero_le_one.trans hN)
    linarith only [h,hNx,hx]
  have hQK (q : TypeIILeftLevel) (hq : q ∈ J) : 0 < leftReferenceLevel q ∧ leftReferenceLevel q ≤ K := by
    rw [typeii_left_reference_level_eq]
    exact (typeII_reference_base_level_bound (hI q hq)).2.2
  have hKr : (K : ℝ) ≤ (4 * x) ^ (4 : ℕ) := by
    unfold K
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hCeil]) _
  have hLog : 1 + Real.log (K : ℝ) ≤ R * x ^ e := by
    have hK : 0 < K := by
      unfold K
      have h' : 0 < ⌈N⌉₊ := by exact_mod_cast (zero_lt_one.trans_le (hN.trans (Nat.le_ceil N)))
      exact pow_pos (Nat.mul_pos (by decide) h') _
    have hLn := Real.log_le_log (by exact_mod_cast hK) hKr
    rw [Real.log_pow,Nat.cast_ofNat] at hLn
    have hp := Real.log_le_rpow_div (show 0 ≤ 4 * x by positivity) he
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx₀.le] at hp
    have hX := Real.one_le_rpow hx he.le
    unfold R
    calc
      _ ≤ 1 + 4 * ((4 : ℝ) ^ e * x ^ e / e) := by linarith only [hLn,hp]
      _ ≤ _ := by
        rw [add_mul, one_mul]
        refine (add_le_add hX ?_)
        exact le_of_eq (by ring)
  have hWeight (q : TypeIILeftLevel) (hq : q ∈ J) : ‖typeIILevelHaarCoeff q‖ ≤
      (32 * D * (4 : ℝ) ^ (4 * e) * x ^ (4 * e)) / (leftReferenceLevel q : ℝ) := by
    let k := leftReferenceLevel q
    have hk := (hQK q hq).1
    letI : NeZero k := ⟨hk.ne'⟩
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
    have hV := gamma0_frame_covolume_real_lower k
    have hV₀ := (div_pos hk₀ (by norm_num : (0 : ℝ) < 32)).trans_le hV
    have hRoot : ((quadraticRoots k).card : ℝ) ≤ D * (4 : ℝ) ^ (4 * e) * x ^ (4 * e) := by
      have hρ' := (show (rho k : ℝ) ≤ (k.divisors.card : ℝ) by exact_mod_cast rho_le_divisor_count k).trans
        (hDiv k hk)
      change ((quadraticRoots k).card : ℝ) ≤ D * (k : ℝ) ^ e at hρ'
      refine hρ'.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk₀.le
        ((show (k : ℝ) ≤ (K : ℝ) by exact_mod_cast (hQK q hq).2).trans hKr) he.le) hD.le).trans_eq ?_)
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ 4 * x),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx₀.le]
      push_cast
      ring
    unfold typeIILevelHaarCoeff
    rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hV₀.le]
    exact ((div_le_div_of_nonneg_right hRoot hV₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (div_pos hk₀ (by norm_num)) hV)).trans_eq
      (by field_simp [hk₀.ne'] <;> ring)
  have hPoint (q : TypeIILeftLevel) (hq : q ∈ J) :
      ‖typeIIPhysicalHaarCorrelation F F ψ (leftReferenceLongScale M q) (leftLevelScale q : ℝ)‖ ≤ H * x := by
    have hScale : 0 < leftLevelScale q := Nat.mul_pos (Nat.mul_pos (hI q hq).2.2.2.2.1 (hI q hq).2.1)
      (pow_pos (hI q hq).1 _)
    exact (typeii_reference_haar_correlation_le w hw ψ hx₀ hXY (left_reference_long_scale_pos hM q)
      (by exact_mod_cast hScale) hA hψ).trans_eq (by unfold H; ring)
  let D' := 32 * H * D * (4 : ℝ) ^ (4 * e) * (x ^ (ν / 256) * x ^ (4 * e) * x)
  have hD' : 0 ≤ D' := by unfold D'; positivity
  let P (q : TypeIILeftLevel) := typeIIActualLevelCoeff b q * typeIILevelHaarCoeff q *
    typeIIPhysicalHaarCorrelation F F ψ (leftReferenceLongScale M q) (leftLevelScale q : ℝ)
  change ‖∑ q ∈ J, P q‖ ≤ _
  have hTerm (q : TypeIILeftLevel) (hq : q ∈ J) : ‖P q‖ ≤ D' * (leftReferenceLevel q : ℝ)⁻¹ := by
    unfold P
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (hCoeff hNx T B b hT hb q hq) (hWeight q hq) (norm_nonneg _) (by positivity))
      (hPoint q hq) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold D'
    ring
  refine (norm_sum_le J P).trans ((Finset.sum_le_sum hTerm).trans ?_)
  · rw [← Finset.mul_sum]
    have hReciprocal := typeii_actual_level_reciprocal ⌈N⌉₊ J hI
    simp only [one_div] at hReciprocal
    refine (mul_le_mul_of_nonneg_left hReciprocal hD').trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hLog 5) hD').trans ?_
    · exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)
    rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le]
    have hExp : ν / 256 + 4 * e + 1 + e * 5 ≤ 1 + ν / 8 := by unfold e; linarith only [hν]
    calc
      _ = C * x ^ (ν / 256 + 4 * e + 1 + e * 5) := by
        unfold D' C
        simp only [Real.rpow_add hx₀,Real.rpow_one,Nat.cast_ofNat]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hExp) hC


abbrev TypeIIPhysicalIndex := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ


def typeIIPhysicalIndices (T : Finset ℕ) (B : ℕ) (M : ℝ) : Finset TypeIIPhysicalIndex :=
  (Finset.Icc 1 B).sigma fun t => (Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊).sigma fun m =>
    (typeIIAllRightCoprime T B t m).sigma fun _ => typeIIAllRightCoprime T B t m


def typeIIDiagonalRoot (i : TypeIIPhysicalIndex) (l : ℤ) : Prop :=
  let t := i.1
  let m := i.2.1
  let n := i.2.2.1
  let n' := i.2.2.2
  (((m * t ^ 2 * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧ (((m * t ^ 2 * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)


def typeIIDiagonalIndex (i : TypeIIPhysicalIndex) : TypeIIReferenceIndex :=
  (i.1,i.2.1,i.2.2.1,i.2.2.2,1)


theorem typeii_diagonal_index_injective : Function.Injective typeIIDiagonalIndex := by
  rintro ⟨t,⟨m,⟨n,n'⟩⟩⟩ ⟨u,⟨k,⟨s,s'⟩⟩⟩ h
  simp only [typeIIDiagonalIndex,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := h
  rfl


def typeIIDiagonalCoeff (ψ : ℝ → ℝ) (M : ℝ) (b : ℕ → ℂ) (i : TypeIIReferenceIndex) : ℂ :=
  let t := i.1
  let m := i.2.1
  let n := i.2.2.1
  let n' := i.2.2.2.1
  (ψ ((m : ℝ) * t / M) : ℂ) * (b (n * t) * conj (b (n' * t)) * (rho (n.gcd n') : ℂ))


theorem typeii_diagonal_index_support {l : ℕ} {i : TypeIIPhysicalIndex}
    (h : typeIIDiagonalRoot i (l : ℤ)) :
    typeIIDiagonalIndex i ∈ typeIIReferenceDivisorBox (l ^ 2 + 1) := by
  rcases i with ⟨t,⟨m,⟨n,n'⟩⟩⟩
  change (((m * t ^ 2 * n : ℕ) : ℤ) ∣ (l : ℤ) ^ 2 + 1) ∧
    (((m * t ^ 2 * n' : ℕ) : ℤ) ∣ (l : ℤ) ^ 2 + 1) at h
  have h₁ : m * t ^ 2 * n ∣ l ^ 2 + 1 := by exact_mod_cast h.1
  have h₂ : m * t ^ 2 * n' ∣ l ^ 2 + 1 := by exact_mod_cast h.2
  have hT : t ∣ m * t ^ 2 * n := ⟨m * t * n,by ring⟩
  have hM : m ∣ m * t ^ 2 * n := ⟨t ^ 2 * n,by ring⟩
  have hI : n ∣ m * t ^ 2 * n := dvd_mul_left _ _
  have hJ : n' ∣ m * t ^ 2 * n' := dvd_mul_left _ _
  have hZ : l ^ 2 + 1 ≠ 0 := by positivity
  simp only [typeIIDiagonalIndex,typeIIReferenceDivisorBox,Finset.mem_product,Nat.mem_divisors]
  exact ⟨⟨hT.trans h₁,hZ⟩,⟨hM.trans h₁,hZ⟩,⟨hI.trans h₁,hZ⟩,⟨hJ.trans h₂,hZ⟩,⟨one_dvd _,hZ⟩⟩


theorem typeii_diagonal_index_coeff_bound {T : Finset ℕ} {B l : ℕ} {i : TypeIIPhysicalIndex}
    {M A : ℝ} (ψ : ℝ → ℝ) (hψ : ∀ z, ‖ψ z‖ ≤ A)
    (b : ℕ → ℂ) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1) (hi : i ∈ typeIIPhysicalIndices T B M)
    (hRoot : typeIIDiagonalRoot i (l : ℤ)) :
    ‖typeIIDiagonalCoeff ψ M b (typeIIDiagonalIndex i)‖ ≤ A * ((l ^ 2 + 1 : ℕ).divisors.card : ℝ) := by
  rcases i with ⟨t,⟨m,⟨n,n'⟩⟩⟩
  obtain ⟨_,hi⟩ := Finset.mem_sigma.mp hi
  obtain ⟨_,hi⟩ := Finset.mem_sigma.mp hi
  obtain ⟨hn,hn'⟩ := Finset.mem_sigma.mp hi
  have hT₁ : n * t ∈ T := ((Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2).1
  have hT₂ : n' * t ∈ T := ((Finset.mem_filter.mp (Finset.mem_filter.mp hn').1).2).1
  have hDiv : n.gcd n' ∣ l ^ 2 + 1 := by
    have hD := typeii_diagonal_index_support hRoot
    simp only [typeIIDiagonalIndex,typeIIReferenceDivisorBox,Finset.mem_product,Nat.mem_divisors] at hD
    exact (Nat.gcd_dvd_left n n').trans hD.2.2.1.1
  have hρ : (rho (n.gcd n') : ℝ) ≤ ((l ^ 2 + 1 : ℕ).divisors.card : ℝ) := by
    exact_mod_cast (rho_le_divisor_count (n.gcd n')).trans
      (Finset.card_le_card (Nat.divisors_subset_of_dvd (by positivity) hDiv))
  unfold typeIIDiagonalCoeff
  dsimp only [typeIIDiagonalIndex]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_conj,Complex.norm_real]
  refine (mul_le_mul (hψ _) (mul_le_mul
    (mul_le_mul (hb _ hT₁) (hb _ hT₂) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
    hρ (Nat.cast_nonneg _) (by positivity)) (by positivity) ((norm_nonneg _).trans (hψ 0))).trans_eq ?_
  ring


set_option maxHeartbeats 2000000 in
theorem typeii_actual_diagonal_power (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
      (T : Finset ℕ) (B : ℕ) (M : ℝ) (ψ : ℝ → ℝ) (hψ : ∀ z, ‖ψ z‖ ≤ A)
      (b : ℕ → ℂ) (hb : ∀ n ∈ T, ‖b n‖ ≤ 1),
      let F := referencePhysicalWindow w (zero_lt_one.trans_le hX) ((zero_lt_one.trans_le hX).trans_le hXY)
      ‖typeIISmoothedPhysicalDiagonal T B ψ M b (Finset.Icc 0 ⌊2 * Y⌋) (fun l => F (l : ℝ))‖ ≤
        C * X ^ (1 + δ) := by
  obtain ⟨C,hC,hBound⟩ := typeii_actual_centered_diagonal_bound w hw hA hδ hδ'
  refine ⟨C,hC,?_⟩
  intro X Y hX hXY T B M ψ hψ b hb F
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let S := P.image Int.toNat
  let J := typeIIPhysicalIndices T B M
  let I (l : ℕ) := (J.filter (fun i => typeIIDiagonalRoot i (l : ℤ))).image typeIIDiagonalIndex
  let c := typeIIDiagonalCoeff ψ M b
  have hSupport (l : ℕ) (_ : l ∈ S) : I l ⊆ typeIIReferenceDivisorBox (l ^ 2 + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact typeii_diagonal_index_support (Finset.mem_filter.mp hp).2
  have hCoeff (l : ℕ) (_ : l ∈ S) (i : TypeIIReferenceIndex) (hi : i ∈ I l) :
      ‖c i‖ ≤ A * ((l ^ 2 + 1 : ℕ).divisors.card : ℝ) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact typeii_diagonal_index_coeff_bound ψ hψ b hb (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hToNat : Set.InjOn Int.toNat (↑P : Set ℤ) := by
    intro l hl l' hl' he
    exact (Int.toNat_of_nonneg (Finset.mem_Icc.mp hl).1).symm.trans
      ((congrArg Int.ofNat he).trans (Int.toNat_of_nonneg (Finset.mem_Icc.mp hl').1))
  have hSum : typeIISmoothedPhysicalDiagonal T B ψ M b P (fun l => F (l : ℝ)) =
      ∑ l ∈ S, ∑ i ∈ I l, c i * F (l : ℝ) * conj (F (l : ℝ)) := by
    let G (p : TypeIIPhysicalIndex) (l : ℤ) : ℂ :=
      c (typeIIDiagonalIndex p) * F (l : ℝ) * conj (F (l : ℝ))
    have hL : typeIISmoothedPhysicalDiagonal T B ψ M b P (fun l => F (l : ℝ)) =
        ∑ p ∈ J, ∑ l ∈ P.filter (fun l => typeIIDiagonalRoot p l), G p l := by
      unfold typeIISmoothedPhysicalDiagonal typeIIIntegerDiagonal J typeIIPhysicalIndices
      simp only [Finset.sum_sigma,Finset.mul_sum,typeIIDiagonalRoot]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
      refine Finset.sum_congr ?_ fun l _ => ?_
      · let pred (l : ℤ) := typeIIDiagonalRoot ⟨t, ⟨m, ⟨n, n'⟩⟩⟩ l
        let decidablePred (l : ℤ) : Decidable (pred l) := by
          change Decidable (((((m * t ^ 2 * n : ℕ) : ℤ) ∣ l ^ 2 + 1) ∧
            (((m * t ^ 2 * n' : ℕ) : ℤ) ∣ l ^ 2 + 1)))
          infer_instance
        exact @Finset.filter_congr_decidable ℤ P pred decidablePred (fun l => Classical.propDecidable (pred l))
      · dsimp only [G,c,typeIIDiagonalCoeff,typeIIDiagonalIndex]
        ring
    rw [hL]
    unfold S
    rw [Finset.sum_image hToNat]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.sum_filter]
    unfold I
    rw [Finset.sum_image typeii_diagonal_index_injective.injOn]
    have hl' : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (Finset.mem_Icc.mp hl).1
    have hl'' : (l.toNat : ℝ) = (l : ℝ) := by exact_mod_cast hl'
    simp only [G,hl',hl'']
  rw [hSum]
  exact hBound hX hXY S I (fun _ => c) hSupport hCoeff


theorem typeii_mixed_profile_from_uniform_power {ι : Type*} (I : Finset ι) (w L R : ι → ℝ) (F : ι → ℂ)
    {x M N U V ν A B C : ℝ} (hx : 2 ≤ x) (hν : 0 < ν) (hM : 0 < M) (hN : 1 ≤ N) (hNx : N ≤ x)
    (hxU : x ≤ U) (hMU : M ≤ U) (hUV : U ≤ V) (hVx : V ≤ x ^ (3 : ℕ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i) :
    let ε := ν / 256
    let K := 16 * x ^ (ν / 16)
    let Z₀ := 1 + U * V / (M * N ^ 2 * (1 + N ^ 2))
    let Z₁ := 1 + M * N ^ 2 / V
    let Z₂ := 1 + N ^ 2
    (∀ i ∈ I, ‖F i‖ ≤ C * Real.sqrt U * (1 + Real.log U) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ ε *
      (Real.sqrt (L i) * Real.sqrt (R i))) →
    (∑ i ∈ I, w i * L i) ≤ A * x ^ (2 * ε) * K ^ 2 * (V / M * N ^ 2) →
    (∑ i ∈ I, w i * R i) ≤ B * x ^ (2 * ε) * N ^ 2 →
    (x ^ 2 / (U * V)) * (∑ i ∈ I, w i * ‖F i‖) ≤
      (16 * (1 + 384 / ν) * C * Real.sqrt A * Real.sqrt B) * x ^ (ν / 8) *
        ((x * N ^ 2 / Real.sqrt M) * (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)) := by
  intro ε K Z₀ Z₁ Z₂ hF hSumL hSumR
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hU := hx₁.trans hxU
  have hN₀ := zero_lt_one.trans_le hN
  have hV := hx₀.trans_le (hxU.trans hUV)
  have hLog : 0 ≤ 1 + Real.log U := by linarith only [Real.log_nonneg hU]
  have hK : 0 ≤ K := by unfold K; positivity
  let k := C * (1 + Real.log U) * (Z₁ * Z₂) ^ ε
  let a := A * x ^ (2 * ε) * K ^ 2
  let b := B * x ^ (2 * ε)
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg hC hLog) (Real.rpow_nonneg (by unfold Z₁ Z₂; positivity) _)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hPoint (i : ι) (hi : i ∈ I) : ‖F i‖ ≤ k * Real.sqrt U * Z₀ ^ (1 / 4 : ℝ) *
      (Real.sqrt (L i) * Real.sqrt (R i)) := (hF i hi).trans_eq (by unfold k; ring)
  have h := typeII_centered_mixed_kernel_bound I w L R F hM hN₀ hx₀ hxU (hxU.trans hUV)
    (show 0 ≤ (1 / 4 : ℝ) by norm_num) (by norm_num) ha hb hk hw hL hR hPoint hSumL hSumR
  have hPower (u : ℝ) : Real.sqrt (x ^ (2 * u)) = x ^ u := by
    rw [show 2 * u = u + u by ring, Real.rpow_add hx₀, ← pow_two, Real.sqrt_sq (Real.rpow_nonneg hx₀.le _)]
  have ha' : Real.sqrt a = Real.sqrt A * x ^ ε * K := by
    unfold a
    rw [Real.sqrt_mul (mul_nonneg hA (Real.rpow_nonneg hx₀.le _)),Real.sqrt_mul hA,hPower,Real.sqrt_sq hK]
  have hb' : Real.sqrt b = Real.sqrt B * x ^ ε := by unfold b; rw [Real.sqrt_mul hB,hPower]
  have hAux := typeii_mixed_logarithmic_power hx hν hU (hUV.trans hVx) hN hNx hM hMU hUV hVx
  let R₀ := (x * N ^ 2 / Real.sqrt M) * (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)
  have hR₀ : 0 ≤ R₀ := by unfold R₀; positivity
  have hCoeff : k * Real.sqrt a * Real.sqrt b ≤
      (16 * (1 + 384 / ν) * C * Real.sqrt A * Real.sqrt B) * x ^ (ν / 8) := by
    rw [ha',hb']
    calc
      _ = (C * Real.sqrt A * Real.sqrt B) * ((1 + Real.log U) * (Z₁ * Z₂) ^ ε * x ^ (2 * ε) * K) := by
        unfold k
        rw [show 2 * ε = ε + ε by ring,Real.rpow_add hx₀]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hAux (by positivity)).trans_eq (by ring)
  exact h.trans (mul_le_mul_of_nonneg_right hCoeff hR₀)


set_option maxHeartbeats 3800000 in
theorem typeii_actual_mixed_physical_centered_bound (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N U V : ℝ},
      1 ≤ M → 1 ≤ N → N ≤ x → x ≤ U → M ≤ U → U ≤ V → V ≤ x ^ (3 : ℕ) →
      V ≤ (16 * x ^ (ν / 16)) * M * N → V ≤ M * N ^ 2 →
      ∀ (A : Finset TypeIILeftLevel) (u : TypeIILeftLevel → ℤ) (a : TypeIILeftLevel → ℂ),
      (∀ q ∈ A, typeIIReferenceIndexBound ⌈N⌉₊ (typeIILeftReferenceIndex q) ∧
        ((q.t * q.common * q.first : ℕ) : ℝ) ≤ 2 * N ∧ ((q.t * q.common * q.second : ℕ) : ℝ) ≤ 2 * N ∧
        IsCoprime (q.first : ℤ) (q.second : ℤ) ∧ (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 ∧ ‖a q‖ ≤ x ^ (ν / 256)) →
      (x ^ 2 / (U * V)) * (∑ q ∈ A, ‖a q‖ * ‖typeIIPhysicalCenteredLevel w₁ w₂ ψ M U V q (u q)‖) ≤
        C * x ^ (ν / 8) * ((x * N ^ 2 / Real.sqrt M) *
          (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)) := by
  let ε := ν / 256
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hKernel⟩ := typeii_centered_physical_window_le w₁ w₂ h₁ h₂ hψC hψ hε
  obtain ⟨L,hL,hLeft⟩ := typeii_actual_left_reference_dyadic_power hε
  obtain ⟨R,hR,hRight⟩ := typeii_actual_right_reference_power hε
  refine ⟨16 * (1 + 384 / ν) * C * Real.sqrt L * Real.sqrt R, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),hLeft] with x hx hLeft
  intro M N U V hM hN hNx hxU hMU hUV hVx hVK hVN A u a hA
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hU := hx₁.trans hxU
  have hU₀ := zero_lt_one.trans_le hU
  have hM₀ := zero_lt_one.trans_le hM
  have hV := hU₀.trans_le hUV
  let K := 16 * x ^ (ν / 16)
  let Z₀ := 1 + U * V / (M * N ^ 2 * (1 + N ^ 2))
  let Z₁ := 1 + M * N ^ 2 / V
  let Z₂ := 1 + N ^ 2
  obtain ⟨hZ₀,hZ₁,hZ₂,hProd,_⟩ := typeii_mixed_auxiliary_scales hx hM₀ hN hMU hUV hVx hNx
  have hK : 1 ≤ K := by
    have h := Real.one_le_rpow hx₁ (show 0 ≤ ν / 16 by positivity)
    unfold K
    linarith only [h]
  let T := typeIIPhysicalLevelShifts M V
  let L' (q : TypeIILeftLevel) := finitePointReferenceEnergy (leftReferenceLevel q) Z₁ (T q)
    (fun v => typeIIFourierLeftFrame (leftReferenceLongScale M q) U
      (left_reference_long_scale_pos hM₀ q) hU₀ (leftReferenceShift q (u q) v)) (fun _ => 1)
  let R' (q : TypeIILeftLevel) := finitePointReferenceEnergy (leftReferenceLevel q) Z₂ (quadraticRoots (leftReferenceLevel q))
    (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
  let F (q : TypeIILeftLevel) := typeIIPhysicalCenteredLevel w₁ w₂ ψ M U V q (u q)
  have hL' (q) : 0 ≤ L' q := finite_point_reference_energy_nonnegative _ hZ₁ _ _ _
  have hR' (q) : 0 ≤ R' q := finite_point_reference_energy_nonnegative _ hZ₂ _ _ _
  have hPoint (q : TypeIILeftLevel) (hq : q ∈ A) : ‖F q‖ ≤ C * Real.sqrt U * (1 + Real.log U) *
      Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ ε * (Real.sqrt (L' q) * Real.sqrt (R' q)) := by
    have hLevel : 0 < leftReferenceLevel q := (typeii_left_reference_level_eq q).symm ▸
      (typeII_reference_base_level_bound (hA q hq).1).2.2.1
    letI : NeZero (leftReferenceLevel q) := ⟨hLevel.ne'⟩
    let M' := leftReferenceLongScale M q
    let hM' : 0 < M' := left_reference_long_scale_pos hM₀ q
    let v₁ := leftReferenceShift q (u q)
    let v₂ := typeIIPhysicalLevelShiftSlope q
    let S' := typeIIPhysicalLevelCofactors M'
    let Z' := fun v : ℤ => typeIIPhysicalLevelRootBox M' U (v₁ v)
    have hS' : ∀ m ∈ S', 0 < m := fun m hm => zero_lt_one.trans_le (Finset.mem_Icc.mp hm).1
    have hBox : ∀ v ∈ T q, ∀ m : ℕ, 0 < m → ∀ z : ℤ, (m ∉ S' ∨ z ∉ Z' v) →
        ψ ((m : ℝ) / M') = 0 ∨ w₁ (((z + v₁ v * (m : ℤ) : ℤ) : ℝ) / U) = 0 :=
      fun v _ => (typeII_physical_first_window_box w₁ ψ h₁ hψ hM' hU₀ (v₁ v)).2
    exact hKernel (leftReferenceLevel q) hM' hU hUV hZ₀ hZ₁ hZ₂ hProd (T q) S' hS' Z' v₁ v₂ hBox
  have hLeft' := hLeft hM hN hMU hUV hNx hVx hK hVK hVN A T u (fun q hq => by
    obtain ⟨hI,hq₁,hq₂,hcop,hInv,_⟩ := hA q hq
    obtain ⟨ht,hn,_,_,_,_⟩ := hI
    exact ⟨(hA q hq).1,hq₁,hq₂,hcop,hInv,fun v hv => typeii_physical_level_shifts_mem hM₀ hV.le ht hn hv⟩)
  have hRight' := hRight x N hN hNx A (fun q hq => (hA q hq).1)
  have hWeight (E : TypeIILeftLevel → ℝ) (hE : ∀ q, 0 ≤ E q) :
      (∑ q ∈ A, ‖a q‖ * E q) ≤ x ^ ε * ∑ q ∈ A, E q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hA q hq).2.2.2.2.2 (hE q)
  have hEl : (∑ q ∈ A, ‖a q‖ * L' q) ≤ L * x ^ (2 * ε) * K ^ 2 * (V / M * N ^ 2) := by
    refine (hWeight L' hL').trans ((mul_le_mul_of_nonneg_left hLeft' (Real.rpow_nonneg hx₀.le ε)).trans_eq ?_)
    rw [show 2 * ε = ε + ε by ring,Real.rpow_add hx₀]
    ring
  have hEr : (∑ q ∈ A, ‖a q‖ * R' q) ≤ R * x ^ (2 * ε) * N ^ 2 := by
    refine (hWeight R' hR').trans ((mul_le_mul_of_nonneg_left hRight' (Real.rpow_nonneg hx₀.le ε)).trans_eq ?_)
    rw [show 2 * ε = ε + ε by ring,Real.rpow_add hx₀]
    ring
  exact typeii_mixed_profile_from_uniform_power A (fun q => ‖a q‖) L' R' F hx hν hM₀ hN hNx
    hxU hMU hUV hVx hL.le hR.le hC (fun q => norm_nonneg _) hL' hR' hPoint hEl hEr


set_option maxHeartbeats 2200000 in
theorem typeii_mixed_offdiag_error_power (w₁ w₂ : 𝓢(ℝ, ℂ)) {ψ : ℝ → ℂ}
    (h₁ : Function.support (w₁ : ℝ → ℂ) ⊆ Icc 1 2) (h₂ : Function.support (w₂ : ℝ → ℂ) ⊆ Icc 1 2)
    (hψC : ContDiff ℝ ∞ ψ) (hψ : Function.support ψ ⊆ Icc 1 2) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N U V : ℝ},
      1 ≤ M → 1 ≤ N → N ≤ x → x ≤ U → M ≤ U → U ≤ V → V ≤ x ^ (3 : ℕ) →
      V ≤ (16 * x ^ (ν / 16)) * M * N → V ≤ M * N ^ 2 →
      ∀ (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ),
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) → (∀ n ∈ T, ‖b n‖ ≤ 1) →
      (x ^ 2 / (U * V)) * ‖4 * typeIIRawOffDiagonal T B b ψ w₁ w₂ M U V -
        typeIIActualHaarProjection T B b ψ M (fun z => w₁ (z / U)) (fun z => w₂ (z / V))‖ ≤
      C * x ^ (ν / 8) * ((x * N ^ 2 / Real.sqrt M) *
        (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := typeii_actual_mixed_physical_centered_bound w₁ w₂ h₁ h₂ hψC hψ hν
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hBound,typeii_actual_level_coeff_small hν] with x hx hBound hCoeff
  intro M N U V hM hN hNx hXU hMU hUV hVx hVK hVN T B b hT hb
  let A := typeIIActualLevels T B
  have hInv (q : TypeIILeftLevel) (hq : q ∈ A) :
      ∃ r : ℤ, (q.second : ℤ) ∣ (q.first : ℤ) * r - 1 :=
    typeii_actual_inverse_exists (typeii_actual_level_data hT hq).2.2.2.2.2
  let u (q : TypeIILeftLevel) := if hq : q ∈ A then (hInv q hq).choose else 0
  have hu (q : TypeIILeftLevel) (hq : q ∈ A) : (q.second : ℤ) ∣ (q.first : ℤ) * u q - 1 := by
    simpa only [u,dif_pos hq] using (hInv q hq).choose_spec
  have hM' := zero_lt_one.trans_le hM
  have hU := zero_lt_one.trans_le (hx.trans hXU)
  rw [typeii_offdiag_centered_level_sum T B hT b w₁ w₂ ψ h₁ h₂ hψ w₁.continuous w₂.continuous
    hψC.continuous hM' hU hUV u hu]
  have hScale : 0 ≤ x ^ 2 / (U * V) := div_nonneg (sq_nonneg x) (mul_nonneg hU.le (hU.le.trans hUV))
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hScale).trans ?_
  simp only [norm_mul]
  refine hBound hM hN hNx hXU hMU hUV hVx hVK hVN A u (typeIIActualLevelCoeff b) (fun q hq => ?_)
  obtain ⟨hI,_,_,hL,hR,hCop⟩ := typeii_actual_level_data hT hq
  exact ⟨hI,hL,hR,hCop.isCoprime,hu q hq,hCoeff hNx T B b hT hb q hq⟩


def typeIIOffProfile (x M N : ℝ) : ℝ :=
  (x * N ^ 2 / Real.sqrt M) * (1 + x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))) ^ (1 / 4 : ℝ)


theorem typeii_actual_haar_difference (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ)
    (F G ψ : ℝ → ℂ) (c : ℂ) {M N D : ℝ} (hM : 0 < M)
    (hT : ∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) (hF : Continuous F) (hG : Continuous G)
    (hψ : Continuous ψ) (hFs : Function.support F ⊆ Icc 0 D) (hGs : Function.support G ⊆ Icc 0 D)
    (hψs : Function.support ψ ⊆ Icc 1 2) :
    let H (z : ℝ) := F z - c * G z
    typeIIActualHaarProjection T B b ψ M H H =
      typeIIActualHaarProjection T B b ψ M F F - 2 * c * typeIIActualHaarProjection T B b ψ M F G +
        c ^ 2 * typeIIActualHaarProjection T B b ψ M G G := by
  intro H
  unfold typeIIActualHaarProjection
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h := (typeii_actual_level_data hT hq).1
  have hs : 0 < leftLevelScale q := Nat.mul_pos (Nat.mul_pos h.2.2.2.2.1 h.2.1) (pow_pos h.1 _)
  rw [typeii_haar_correlation_difference F G ψ c (left_reference_long_scale_pos hM q) (by exact_mod_cast hs)
    hF hG hψ hFs hGs hψs]
  ring


theorem typeii_scaled_window_support (w : ℝ → ℂ) (hw : Function.support w ⊆ Icc 1 2)
    {U Y : ℝ} (hU : 0 < U) (hUY : U ≤ Y) :
    Function.support (fun z : ℝ => w (z / U)) ⊆ Icc 0 (2 * Y) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := hw hz
  exact ⟨hU.le.trans ((one_le_div hU).mp h₁),
    ((div_le_iff₀ hU).mp h₂).trans (mul_le_mul_of_nonneg_left hUY (by norm_num))⟩


set_option maxHeartbeats 4500000 in
theorem typeii_smoothed_second_moment_power (w : 𝓢(ℝ, ℂ))
    (hwr : ∀ z, (w z).im = 0) (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    (ψ : ℝ → ℝ) (hψC : ContDiff ℝ ∞ ψ) (hψs : Function.support ψ ⊆ Icc 1 2)
    {A ν : ℝ} (hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A) (hν : 0 < ν) (hν' : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N Y : ℝ},
      1 ≤ M → 1 ≤ N → N ≤ x → M ≤ x → x ≤ Y → Y ≤ x ^ (3 : ℕ) →
      Y ≤ (16 * x ^ (ν / 16)) * M * N → Y ≤ M * N ^ 2 →
      ∀ (T : Finset ℕ) (B : ℕ) (b : ℕ → ℂ),
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) → (∀ n ∈ T, ‖b n‖ ≤ 1) →
      ∀ hx : 0 < x, ∀ hXY : x ≤ Y,
        let F := referencePhysicalWindow w hx (hx.trans_le hXY)
        (typeIISmoothPhysicalMoment T B ψ M b (Finset.Icc 0 ⌊2 * Y⌋) (fun l => F (l : ℝ))).re ≤
          C * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
  let Ψ (z : ℝ) := (ψ z : ℂ)
  have hΨs : Function.support Ψ ⊆ Icc 1 2 := by
    intro z hz
    exact hψs (fun h => hz (by simp only [Ψ,h,Complex.ofReal_zero]))
  have hΨC : ContDiff ℝ ∞ Ψ := Complex.ofRealCLM.contDiff.comp hψC
  have hΨ (z : ℝ) (_ : z ∈ Icc (1 : ℝ) 2) : ‖Ψ z‖ ≤ A := by simpa only [Ψ,Complex.norm_real] using hψ z
  obtain ⟨K,hK,hOff⟩ := typeii_mixed_offdiag_error_power w w hws hws hΨC hΨs hν
  obtain ⟨D,hD,hDiag⟩ := typeii_actual_diagonal_power w hws hA (by positivity : 0 < ν / 8)
    (by linarith only [hν'] : ν / 8 ≤ 1)
  obtain ⟨L,hL,hHaar⟩ := typeii_actual_haar_power w hwr Ψ hA hΨ hν
  refine ⟨D + L + K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hOff,hHaar] with x hx hOff hHaar
  intro M N Y hM hN hNx hMx hXY hYx hVK hVN T B b hT hb hx₀ hXY' F
  let Y₀ := hx₀.trans_le hXY
  let P : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let c := x / Y
  let Sz (U : ℝ) (z : ℝ) := w (z / U)
  let Raw (U V : ℝ) := typeIIRawOffDiagonal T B b Ψ w w M U V
  let Haar (U V : ℝ) := typeIIActualHaarProjection T B b Ψ M (Sz U) (Sz V)
  let Err (U V : ℝ) := 4 * Raw U V - Haar U V
  let R := K * x ^ (ν / 8) * typeIIOffProfile x M N
  have hc : 0 ≤ c := div_nonneg hx₀.le Y₀.le
  have hR : 0 ≤ R := by unfold R typeIIOffProfile; positivity
  have hD₁ := hDiag hx hXY T B M ψ hψ b hb
  have hL₁ := hHaar (zero_lt_one.trans_le hM) hN hNx hx₀ hXY T B b hT hb
  have hE₁ := hOff hM hN hNx le_rfl hMx le_rfl (hXY.trans hYx) (hXY.trans hVK) (hXY.trans hVN) T B b hT hb
  have hE₂ := hOff hM hN hNx le_rfl hMx hXY hYx hVK hVN T B b hT hb
  have hE₃ := hOff hM hN hNx hXY (hMx.trans hXY) le_rfl hYx hVK hVN T B b hT hb
  have he₁ : ‖Err x x‖ ≤ R := by
    simpa only [Err,Raw,Haar,Sz,R,typeIIOffProfile,pow_two,div_self (mul_ne_zero hx₀.ne' hx₀.ne'),one_mul] using hE₁
  have he₂ : c * ‖Err x Y‖ ≤ R := by
    have he : x ^ 2 / (x * Y) = c := by unfold c; field_simp [hx₀.ne',Y₀.ne'] <;> ring
    simpa only [Err,Raw,Haar,Sz,R,typeIIOffProfile,he] using hE₂
  have he₃ : c ^ 2 * ‖Err Y Y‖ ≤ R := by
    have hc₂ : c ^ 2 = x ^ 2 / (Y * Y) := by dsimp [c]; rw [div_pow, pow_two Y]
    rw [hc₂]
    exact hE₃
  have hF (z : ℝ) : F z = Sz x z - (c : ℂ) * Sz Y z :=
    reference_physical_window_apply w hx₀ (hx₀.trans_le hXY') z
  have hHR := congrArg Complex.re (typeii_actual_haar_difference T B b (Sz x) (Sz Y) Ψ (c : ℂ)
    (zero_lt_one.trans_le hM) hT (w.continuous.comp (continuous_id.div_const x))
    (w.continuous.comp (continuous_id.div_const Y)) hΨC.continuous
    (typeii_scaled_window_support w hws hx₀ hXY) (typeii_scaled_window_support w hws Y₀ le_rfl) hΨs)
  have hC₂ : ((2 : ℂ) * (c : ℂ)) = ((2 * c : ℝ) : ℂ) := by push_cast; rfl
  have hFfun : (fun z : ℝ => Sz x z - (c : ℂ) * Sz Y z) = (fun z => F z) := funext fun z => (hF z).symm
  simp only [hFfun,hC₂,← Complex.ofReal_pow,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hHR
  have hOffR := typeii_smoothed_offdiag_difference_re T B ψ M b P (fun l => Sz x l) (fun l => Sz Y l) c
  have hFR (l : ℤ) : Sz x l - (c : ℂ) * Sz Y l = F l := (hF l).symm
  simp only [hFR] at hOffR
  rw [typeii_smoothed_offdiag_eq_raw T B ψ M b w w hws hws hwr hx₀ hx₀ hXY hXY,
    typeii_smoothed_offdiag_eq_raw T B ψ M b w w hws hws hwr hx₀ Y₀ hXY le_rfl,
    typeii_smoothed_offdiag_eq_raw T B ψ M b w w hws hws hwr Y₀ Y₀ le_rfl le_rfl] at hOffR
  have hWin (U V : ℝ) : (Err U V).re = 4 * (Raw U V).re - (Haar U V).re := by
    have hre : (4 : ℂ).re = 4 := by norm_num
    have him : (4 : ℂ).im = 0 := by norm_num
    simp only [Err, Complex.sub_re, Complex.mul_re, hre, him, zero_mul, sub_zero]
  have hExx : (Err x x).re ≤ R := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans he₁)
  have hExy : -(c * (Err x Y).re) ≤ R := by
    have h : -(Err x Y).re ≤ ‖Err x Y‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    simpa only [mul_neg] using (mul_le_mul_of_nonneg_left h hc).trans he₂
  have hEyy : c ^ 2 * (Err Y Y).re ≤ R :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (sq_nonneg c)).trans he₃
  have hX : 0 ≤ typeIIOffProfile x M N := by unfold typeIIOffProfile; positivity
  have hHaarRe := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hL₁)
  have hDiagRe := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hD₁)
  rw [typeii_smoothed_physical_moment_split,Complex.add_re]
  have hE := (show (typeIISmoothedPhysicalOffDiagonal T B ψ M b P (fun l => F l) (fun l => F l)).re ≤
      L * x ^ (1 + ν / 8) + R by
    simp only [hWin] at hExx hExy hEyy
    change _ = (Raw x x).re - 2 * c * (Raw x Y).re + c ^ 2 * (Raw Y Y).re at hOffR
    change _ = (Haar x x).re - 2 * c * (Haar x Y).re + c ^ 2 * (Haar Y Y).re at hHR
    nlinarith only [hOffR,hHR,hExx,hExy,hEyy,hHaarRe,
      mul_nonneg hL (Real.rpow_nonneg hx₀.le (1 + ν / 8))])
  refine (add_le_add hDiagRe hE).trans ?_
  rw [Real.rpow_add hx₀,Real.rpow_one]
  unfold R
  nlinarith only [mul_nonneg hD (mul_nonneg (Real.rpow_nonneg hx₀.le (ν / 8)) hX),
    mul_nonneg hL (mul_nonneg (Real.rpow_nonneg hx₀.le (ν / 8)) hX),
    mul_nonneg hK (mul_nonneg (Real.rpow_nonneg hx₀.le (ν / 8)) hx₀.le)]


theorem typeii_off_profile_rescale {x M N c : ℝ} (hx : 0 < x) (hM : 0 < M) (hN : 0 < N)
    (hc : 1 / 2 ≤ c) :
    typeIIOffProfile x (c * M) N ≤ 4 * typeIIOffProfile x M N := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc
  have hc' : 1 / 2 ≤ Real.sqrt c := by
    apply (Real.le_sqrt (by norm_num) hc₀.le).mpr
    linarith only [hc]
  have hS : Real.sqrt M / 2 ≤ Real.sqrt (c * M) := by
    rw [Real.sqrt_mul hc₀.le,div_eq_mul_inv,mul_comm (Real.sqrt M)]
    exact mul_le_mul_of_nonneg_right (by convert hc' using 1 <;> norm_num) (Real.sqrt_nonneg M)
  have h1 : x * N ^ 2 / Real.sqrt (c * M) ≤ 2 * (x * N ^ 2 / Real.sqrt M) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < Real.sqrt M / 2) hS).trans_eq ?_
    field_simp [(Real.sqrt_pos_of_pos hM).ne'] <;> ring
  let u := x ^ 2 / (M * N ^ 2 * (1 + N ^ 2))
  let v := x ^ 2 / ((c * M) * N ^ 2 * (1 + N ^ 2))
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have h2 : v ≤ 2 * u := by
    unfold u v
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ M * N ^ 2 * (1 + N ^ 2) by positivity)
    calc
      _ ≤ x ^ 2 / ((1 / 2 : ℝ) * (M * N ^ 2 * (1 + N ^ 2))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (h.trans_eq (by ring))
      _ = _ := by field_simp [hM.ne',hN.ne',show 1 + N ^ 2 ≠ 0 by positivity] <;> ring
  have hPow : (1 + v) ^ (1 / 4 : ℝ) ≤ 2 * (1 + u) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (2 * (1 + u)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [h2]) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + u) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        have hTwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = _ := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg (by positivity) _)
  unfold typeIIOffProfile
  exact (mul_le_mul h1 hPow (Real.rpow_nonneg (by positivity : 0 ≤ 1 + v) _) (by positivity)).trans_eq (by ring)


theorem typeii_actual_first_moment_power {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ {M N : ℝ}, 1 ≤ N → N ≤ M → M ≤ x →
      ∀ (S T : Finset ℕ) (a : ℕ → ℂ),
        (∀ m ∈ S, (m : ℝ) ∈ Ioc M (2 * M)) →
        (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ≤ 2 * N) →
        (∀ m ∈ S, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
      (∑ j ∈ typeIIGcdLeft (typeIIGcdSplit S T), (rho (j.2 * j.1 ^ 2) : ℝ) * ‖a (j.2 * j.1)‖ ^ 2) ≤
        C * x ^ (ν / 8) * M := by
  have hρ (δ : ℝ) (hδ : 0 < δ) : ∃ K > 0, ∀ q > 0, (rho q : ℝ) ≤ K * (q : ℝ) ^ δ := by
    obtain ⟨K,hK,hDiv⟩ := divisor_count_le_rpow hδ
    refine ⟨K + 1,by positivity,fun q hq => ?_⟩
    exact ((by exact_mod_cast rho_le_divisor_count q : (rho q : ℝ) ≤ (q.divisors.card : ℝ)).trans
      (hDiv q hq)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let e := ν / 128
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A,hA,hDiv⟩ := divisor_count_le_rpow he
  obtain ⟨C,hC,hCount⟩ := typeII_left_root_moment_le (by positivity : 0 < ν / 16) (fun n => (rho n : ℝ)) hρ
  let C₀ := C * 2 * (2 : ℝ) ^ (ν / 16)
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  have hBig := (tendsto_rpow_atTop (show 0 < 2 * e by positivity)).eventually_ge_atTop (A ^ 2 * (2 : ℝ) ^ (2 * e))
  filter_upwards [eventually_ge_atTop (1 : ℝ),hBig] with x hx hxA
  intro M N hN hNM hMx S T a hS hT ha
  let L := typeIIGcdLeft (typeIIGcdSplit S T)
  let B := ⌊2 * N⌋₊
  let U := ⌈M⌉₊
  let V := ⌈N⌉₊
  have hM := hN.trans hNM
  have hNx := hNM.trans hMx
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  have hx₀ := zero_lt_one.trans_le hx
  have hS' (m : ℕ) (hm : m ∈ S) : 0 < m := by exact_mod_cast hM₀.trans (hS m hm).1
  have hB (n : ℕ) (hn : n ∈ T) : n ≤ B := Nat.le_floor (hT n hn).2
  have hBC : B ≤ 2 * V := by
    have h : 2 * N ≤ ((2 * V : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil N) (by norm_num)
    simpa only [B,Nat.floor_natCast] using Nat.floor_mono h
  have hU : (U : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one hM₀.le).le.trans (by linarith only [hM])
  have hV : (V : ℝ) ≤ 2 * N := (Nat.ceil_lt_add_one hN₀.le).le.trans (by linarith only [hN])
  have hData (j : ℕ × ℕ) (hj : j ∈ L) :=
    typeii_gcd_left_level hS' (fun n hn => (hT n hn).1) hB hj
  have hLeft (j : ℕ × ℕ) (hj : j ∈ L) :
      0 < j.1 ∧ j.1 ≤ 2 * V ∧ 0 < j.2 ∧ j.2 * j.1 ≤ 2 * U := by
    obtain ⟨ht,htB,hm,hmS⟩ := hData j hj
    refine ⟨ht,htB.trans hBC,hm,?_⟩
    have hMul : 2 * M ≤ ((2 * U : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil M) (by norm_num)
    exact_mod_cast (hS _ hmS).2.trans hMul
  have hNorm (j : ℕ × ℕ) (hj : j ∈ L) : ‖a (j.2 * j.1)‖ ≤ x ^ (ν / 32) := by
    obtain ⟨ht,_,hm,hmS⟩ := hData j hj
    let n := j.2 * j.1
    have hn : 0 < n := Nat.mul_pos hm ht
    have hN' : (n : ℝ) ≤ 2 * x := (hS n hmS).2.trans (mul_le_mul_of_nonneg_left hMx (by norm_num))
    calc
      _ ≤ (n.divisors.card : ℝ) ^ 2 := ha n hmS
      _ ≤ (A * (2 * x) ^ e) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((hDiv n hn).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hN' he.le) hA.le)) _
      _ = (A ^ 2 * (2 : ℝ) ^ (2 * e)) * x ^ (2 * e) := by
        rw [mul_pow,← Real.rpow_mul_natCast (by positivity),Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le]
        push_cast
        ring
      _ ≤ x ^ (2 * e) * x ^ (2 * e) := mul_le_mul_of_nonneg_right hxA (Real.rpow_nonneg hx₀.le _)
      _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; unfold e; ring
  have h := hCount (show 1 ≤ 2 * x by linarith only [hx]) U V
    (hU.trans (by linarith only [hMx])) (hV.trans (by linarith only [hNx])) L hLeft a hNorm
    (Real.rpow_nonneg hx₀.le _)
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hC.le)
    (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le,← Real.rpow_mul_natCast hx₀.le]
  unfold C₀
  have heq : x ^ (ν / 16) * x ^ (ν / 32 * ↑(2 : ℕ)) = x ^ (ν / 8) := by
    rw [← Real.rpow_add hx₀]; congr 1; push_cast; ring
  rw [show C * (2 * M) * ((2 : ℝ) ^ (ν / 16) * x ^ (ν / 16)) * x ^ (ν / 32 * ↑(2 : ℕ)) =
    (C * 2 * (2 : ℝ) ^ (ν / 16)) * (x ^ (ν / 16) * x ^ (ν / 32 * ↑(2 : ℕ))) * M by ring,heq]


theorem typeii_power_from_positive_moments {x M N ν C D L R : ℝ}
    (hx : 0 < x) (hM : 0 < M) (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (z : ℂ) (hCS : ‖z‖ ≤ Real.sqrt L * Real.sqrt R)
    (hL : L ≤ C * x ^ (ν / 8) * M)
    (hRight : R ≤ D * x ^ (ν / 8) * (x + typeIIOffProfile x M N)) :
    ‖z‖ ≤
      (Real.sqrt C * (Real.sqrt D + Real.sqrt D)) * x ^ (ν / 8) *
        (M ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) +
          M ^ (1 / 4 : ℝ) * N * x ^ (1 / 2 : ℝ) *
            (1 + x / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ)) := by
  let D₀ := min R (D * x ^ (ν / 8) * x)
  let E := R - D₀
  have hD₀ : 0 ≤ D₀ := le_min hR (by positivity)
  have hE : 0 ≤ E := sub_nonneg.mpr (min_le_left _ _)
  have hD₀' : D₀ ≤ D * x ^ (ν / 8) * x := min_le_right _ _
  have hE' : E ≤ D * x ^ (ν / 8) * typeIIOffProfile x M N := by
    unfold E D₀
    rcases le_total R (D * x ^ (ν / 8) * x) with h | h
    · rw [min_eq_left h,sub_self]
      unfold typeIIOffProfile
      positivity
    · rw [min_eq_right h]
      linarith only [hRight]
  have hSum : (R : ℂ) = (D₀ : ℂ) + (0 : ℂ) + (E : ℂ) := by
    simp only [add_zero,← Complex.ofReal_add]
    congr 1
    unfold E
    ring
  have h := typeII_bound_of_second_moment_split (θ := 1 / 4) (η := ν / 8) (A := 1) (B := 1)
    (C₁ := C) (C₂ := D) (C₃ := 0) (C₄ := D) hM hN hx (by norm_num)
    zero_le_one zero_le_one hC hD le_rfl hD hR z (D₀ : ℂ) 0 (E : ℂ) hCS
    (by simpa only [one_pow,mul_one] using hL) hSum
    (by simpa only [Complex.norm_real,Real.norm_of_nonneg hD₀,one_pow,mul_one] using hD₀')
    (by simp) (by simpa only [Complex.norm_real,Real.norm_of_nonneg hE,one_pow,mul_one,typeIIOffProfile] using hE')
  simpa only [add_zero,mul_one] using h


theorem typeii_moment_profile_at_double {x M N : ℝ} (hx : 0 < x) (hM : 0 < M) (hN : 0 < N) :
    M ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) +
      M ^ (1 / 4 : ℝ) * N * x ^ (1 / 2 : ℝ) * (1 + x / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) ≤
    M ^ (1 / 2 : ℝ) * (2 * x) ^ (1 / 2 : ℝ) +
      M ^ (1 / 4 : ℝ) * N * (2 * x) ^ (1 / 2 : ℝ) *
        (1 + (2 * x) / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) := by
  have h : x ≤ 2 * x := by linarith only [hx]
  have hPow := Real.rpow_le_rpow hx.le h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine add_le_add (mul_le_mul_of_nonneg_left hPow (by positivity)) ?_
  have hLeft := mul_le_mul_of_nonneg_left hPow (show 0 ≤ M ^ (1 / 4 : ℝ) * N by positivity)
  have hRight : (1 + x / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) ≤
    (1 + (2 * x) / (M ^ (1 / 2 : ℝ) * N ^ 2)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (add_le_add (le_refl (1 : ℝ))
      (div_le_div_of_nonneg_right h (show 0 ≤ M ^ (1 / 2 : ℝ) * N ^ 2 by positivity))) (by norm_num)
  exact mul_le_mul hLeft hRight (by positivity) (by positivity)


theorem typeii_cofactor_bump_norm_le_one (z : ℝ) : ‖typeIICofactorBump z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (typeii_cofactor_bump_properties.2.2.1 z)]
  unfold typeIICofactorBump
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (by norm_num)


end Conjectures.QuadraticPrimes.RedAForcedTypeII
end

/-! === Part5_ClassTypeII.lean === -/

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff MatrixGroups Topology ComplexConjugate
open Finset MeasureTheory MeasureTheory.Measure Set Filter Matrix
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedTypeII

namespace Conjectures.QuadraticPrimes.RedAForcedTypeIIWrap

/-! ## Smoothed second-moment majorant (4 private helpers from LpfAnalyticRemainder) -/

theorem class_typeii_cofactor_bump_cover :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      1 ≤ A * (typeIICofactorBump (t / (3 / 4)) + typeIICofactorBump (t / (5 / 4))) := by
  let f (t : ℝ) := typeIICofactorBump (t / (3 / 4)) + typeIICofactorBump (t / (5 / 4))
  obtain ⟨hC, _, hN, hP⟩ := typeii_cofactor_bump_properties
  have hf : Continuous f :=
    (hC.continuous.comp (continuous_id.div_const _)).add (hC.continuous.comp (continuous_id.div_const _))
  have hPos (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : 0 < f t := by
    unfold f
    by_cases h : t ≤ 11 / 8
    · exact add_pos_of_pos_of_nonneg (hP _ ⟨by linarith only [ht.1], by linarith only [h]⟩) (hN _)
    · exact add_pos_of_nonneg_of_pos (hN _) (hP _ ⟨by linarith only [lt_of_not_ge h], by linarith only [ht.2]⟩)
  obtain ⟨t, ht, hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hf.continuousOn
  refine ⟨(f t)⁻¹, inv_pos.mpr (hPos t ht), fun s hs => ?_⟩
  have h := hMin hs
  change 1 ≤ (f t)⁻¹ * f s
  rw [inv_mul_eq_div]
  exact (one_le_div (hPos t ht)).mpr h

theorem class_typeii_cofactor_smooth_majorizes_moment :
    ∃ A : ℝ, 0 < A ∧ ∀ {M : ℝ}, 0 < M → ∀ (S T : Finset ℕ), S ⊆ T →
      (∀ m ∈ S, (m : ℝ) ∈ Set.Icc M (2 * M)) →
      ∀ F : ℕ → ℝ, (∀ m ∈ T, 0 ≤ F m) →
      (∑ m ∈ S, F m) ≤
        A * ((∑ m ∈ T, typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) * F m) +
          ∑ m ∈ T, typeIICofactorBump ((m : ℝ) / ((5 / 4) * M)) * F m) := by
  obtain ⟨A, hA, hCover⟩ := class_typeii_cofactor_bump_cover
  have hB := typeii_cofactor_bump_properties.2.2.1
  refine ⟨A, hA, ?_⟩
  intro M hM S T hST hS F hF
  have hPoint (m : ℕ) (hm : m ∈ S) :
      1 ≤ A * (typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) +
        typeIICofactorBump ((m : ℝ) / ((5 / 4) * M))) := by
    obtain ⟨h₀, h₁⟩ := hS m hm
    have ht : (m : ℝ) / M ∈ Set.Icc 1 2 := ⟨(le_div_iff₀ hM).mpr (by simpa using h₀), (div_le_iff₀ hM).mpr h₁⟩
    simpa only [div_div, mul_comm M] using hCover _ ht
  calc
    _ ≤ ∑ m ∈ S, (A * (typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) +
        typeIICofactorBump ((m : ℝ) / ((5 / 4) * M)))) * F m := by
      refine Finset.sum_le_sum fun m hm => ?_
      exact le_mul_of_one_le_left (hF m (hST hm)) (hPoint m hm)
    _ ≤ ∑ m ∈ T, (A * (typeIICofactorBump ((m : ℝ) / ((3 / 4) * M)) +
        typeIICofactorBump ((m : ℝ) / ((5 / 4) * M)))) * F m :=
      Finset.sum_le_sum_of_subset_of_nonneg hST (fun m hm _ =>
        mul_nonneg (mul_nonneg hA.le (add_nonneg (hB _) (hB _))) (hF m hm))
    _ = _ := by simp only [mul_assoc, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem class_typeii_cofactor_padding {M M' : ℝ} (hM' : 0 < M') (hM : M' ≤ M)
    {t : ℕ} (ht : 0 < t) (ψ : ℝ → ℝ) (hψ : Function.support ψ ⊆ Icc 1 2) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ioc 0 ⌊2 * M / (t : ℝ)⌋₊, ψ ((m : ℝ) * t / M') * f m) =
      ∑ m ∈ Finset.Ioc 0 ⌊2 * M' / (t : ℝ)⌋₊, ψ ((m : ℝ) * t / M') * f m := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hFloor : ⌊2 * M' / (t : ℝ)⌋₊ ≤ ⌊2 * M / (t : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) ht'.le)
  refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_right hFloor) (fun m hm hNot => ?_)).symm
  suffices h : ψ ((m : ℝ) * t / M') = 0 by rw [h, zero_mul]
  by_contra h
  have hm' : (m : ℝ) ≤ 2 * M' / (t : ℝ) :=
    (le_div_iff₀ ht').mpr ((div_le_iff₀ hM').mp (hψ h).2)
  exact hNot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,
    (Nat.le_floor_iff (by positivity)).mpr hm'⟩)

set_option maxHeartbeats 1300000 in
theorem class_typeii_actual_second_moment_smoothed_cover :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {S T : Finset ℕ} {B : ℕ},
      (∀ m ∈ S, (m : ℝ) ∈ Icc M (2 * M)) →
      (∀ n ∈ T, Squarefree n) → (∀ n ∈ T, n ≤ B) →
      ∀ (b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ),
      (typeIIPhysicalSecondMoment S T b P F).re ≤ C *
        ((typeIISmoothPhysicalMoment T B typeIICofactorBump ((3 / 4) * M) b P F).re +
          (typeIISmoothPhysicalMoment T B typeIICofactorBump ((5 / 4) * M) b P F).re) := by
  obtain ⟨C, hC, hCover⟩ := class_typeii_cofactor_smooth_majorizes_moment
  refine ⟨C, hC, ?_⟩
  intro M hM S T B hS hT hB b P F
  have hS' (m : ℕ) (hm : m ∈ S) : 0 < m := by
    exact_mod_cast hM.trans_le (hS m hm).1
  rw [typeii_physical_second_moment_by_left hS' hT hB]
  unfold typeIISmoothPhysicalMoment
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum (fun t ht => ?_)
  have ht₀ := (Finset.mem_Icc.mp ht).1
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht₀
  let L := typeIIGcdLeft (typeIIGcdSplit S T)
  let S' := typeIILeftCofactors L t
  let U := (5 / 4 : ℝ) * M
  let D := (3 / 4 : ℝ) * M
  let T' := Finset.Ioc 0 ⌊2 * U / (t : ℝ)⌋₊
  let f (m : ℕ) := (typeIIPhysicalMomentAt T B t m b P F).re
  have hL (m : ℕ) (hm : m ∈ S') : 0 < m ∧ (m : ℝ) ∈ Icc (M / t) (2 * (M / t)) := by
    have h := typeii_gcd_left_level hS' hT hB (typeii_mem_left_cofactors.mp hm)
    obtain ⟨hlo, hhi⟩ := hS (m * t) h.2.2.2
    push_cast at hlo hhi
    refine ⟨h.2.2.1, (div_le_iff₀ ht').2 hlo, ?_⟩
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ht').2 hhi
  have hST : S' ⊆ T' := by
    intro m hm
    refine Finset.mem_Ioc.mpr ⟨(hL m hm).1, (Nat.le_floor_iff (by unfold U; positivity)).mpr ?_⟩
    refine (hL m hm).2.2.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold U; linarith only [hM]) ht'.le
  have hψ := typeii_cofactor_bump_properties.2.1.trans Ioo_subset_Icc_self
  have h := hCover (div_pos hM ht') S' T' hST (fun m hm => (hL m hm).2) f
    (fun m hm => typeii_physical_moment_at_nonneg hT ht₀ (Finset.mem_Ioc.mp hm).1 b P F)
  have hDiv (c : ℝ) (hc : c ≠ 0) (m : ℕ) :
      (m : ℝ) / (c * (M / t)) = (m : ℝ) * t / (c * M) := by field_simp [hc, hM.ne', ht'.ne']
  simp only [hDiv (3 / 4) (by norm_num), hDiv (5 / 4) (by norm_num)] at h
  change _ ≤ C * ((∑ m ∈ T', typeIICofactorBump ((m : ℝ) * t / D) * f m) +
    ∑ m ∈ T', typeIICofactorBump ((m : ℝ) * t / U) * f m) at h
  rw [class_typeii_cofactor_padding (M := U) (M' := D) (by unfold D; positivity)
    (by unfold U D; linarith only [hM]) ht₀ typeIICofactorBump hψ f] at h
  exact h

/-! ## Class-restricted physical root counts and Cauchy-Schwarz reduction -/

def classPhysicalRootCount (q₀ r₀ : ℕ) (P : Finset ℤ) (F : ℤ → ℂ) (k : ℕ) : ℂ :=
  ∑ l ∈ P.filter (fun (l : ℤ) => (q₀ : ℤ) ∣ l - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ l ^ 2 + 1), F l

def isClassQuadraticRoot {q₀ q : ℕ} (hq : q₀ ∣ q) (r₀ : ℕ) (z : QuadraticRootResidue q) : Prop :=
  ZMod.castHom hq (ZMod q₀) z.val = (r₀ : ZMod q₀)

theorem isClassQuadraticRoot_restrict {q₀ a b : ℕ} (h₁ : q₀ ∣ a) (h₂ : a ∣ b) (r₀ : ℕ)
    (z : QuadraticRootResidue b) :
    isClassQuadraticRoot h₁ r₀ (restrictQuadraticRoot h₂ z) ↔
      isClassQuadraticRoot (h₁.trans h₂) r₀ z := by
  unfold isClassQuadraticRoot restrictQuadraticRoot
  dsimp only
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

theorem class_integer_sum_over_root_classes {q₀ r₀ k : ℕ} [NeZero (q₀ * k)]
    (P : Finset ℤ) (F : ℤ → ℂ) :
    (∑ z ∈ Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ k) r₀),
        typeIIIntegerProgression P F z) =
      classPhysicalRootCount q₀ r₀ P F k := by
  classical
  unfold typeIIIntegerProgression classPhysicalRootCount
  have hL : (∑ z ∈ Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ k) r₀),
      ∑ l ∈ P.filter (fun l : ℤ => z.val = (l : ZMod (q₀ * k))), F l) =
      ∑ l ∈ P, ∑ z ∈ Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ k) r₀),
        if z.val = (l : ZMod (q₀ * k)) then F l else 0 := by
    calc _ = ∑ z ∈ Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ k) r₀),
              ∑ l ∈ P, if z.val = (l : ZMod (q₀ * k)) then F l else 0 := by
          apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_filter]
      _ = _ := Finset.sum_comm
  rw [hL, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hcond : (q₀ : ℤ) ∣ l - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ l ^ 2 + 1
  · rw [ite_eq_left hcond]
    have hroot : ((l : ZMod (q₀ * k)) ^ 2 + 1) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (l ^ 2 + 1) (q₀ * k)).mpr hcond.2
      simpa using this
    let z₀ : QuadraticRootResidue (q₀ * k) := ⟨(l : ZMod (q₀ * k)), hroot⟩
    have hz₀_class : isClassQuadraticRoot (dvd_mul_right q₀ k) r₀ z₀ := by
      unfold isClassQuadraticRoot
      dsimp only [z₀]
      rw [map_intCast]
      have hsub : ((l - (r₀ : ℤ) : ℤ) : ZMod q₀) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (l - (r₀ : ℤ)) q₀).mpr hcond.1
      rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hsub
      exact hsub
    rw [Finset.sum_eq_single z₀]
    · simp [z₀]
    · intro z _ hne
      have hval : z.val ≠ (l : ZMod (q₀ * k)) := fun h => hne (Subtype.ext h)
      simp [hval]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀_class⟩)
  · rw [ite_eq_right hcond]
    apply Finset.sum_eq_zero
    intro z hz
    have hz_class := (Finset.mem_filter.mp hz).2
    by_cases heq : z.val = (l : ZMod (q₀ * k))
    · exfalso
      apply hcond
      refine ⟨?_, ?_⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
        unfold isClassQuadraticRoot at hz_class
        rw [heq, map_intCast] at hz_class
        exact hz_class
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := z.property
        rw [heq] at this
        simpa using this
    · simp [heq]

theorem class_quadratic_roots_card_eq_rho {q₀ r₀ k : ℕ} [NeZero q₀] [NeZero k] [NeZero (q₀ * k)]
    (hcop : q₀.Coprime k) (hroot : q₀ ∣ r₀ ^ 2 + 1) :
    (Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ k) r₀)).card = rho k := by
  classical
  have hr₀_zmod : (r₀ : ZMod q₀) ^ 2 + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r₀ ^ 2 + 1) q₀).mpr hroot
    simpa using this
  let z₀ : QuadraticRootResidue q₀ := ⟨(r₀ : ZMod q₀), hr₀_zmod⟩
  let e := quadraticRootsCrtEquiv hcop
  have hbij : (Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ k) r₀)).card =
      Fintype.card (QuadraticRootResidue k) := by
    refine Finset.card_bij (fun z _ => (e z).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ h2
      apply e.injective
      apply Prod.ext
      · have h1₁ : (e z₁).1 = z₀ := by
          apply Subtype.ext
          have := restrict_quadratic_root_mul_fst hcop z₁
          rw [← this]
          exact (Finset.mem_filter.mp hz₁).2
        have h1₂ : (e z₂).1 = z₀ := by
          apply Subtype.ext
          have := restrict_quadratic_root_mul_fst hcop z₂
          rw [← this]
          exact (Finset.mem_filter.mp hz₂).2
        rw [h1₁, h1₂]
      · exact h2
    · intro y _
      refine ⟨e.symm (z₀, y), ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := restrict_quadratic_root_mul_fst hcop (e.symm (z₀, y))
      rw [Equiv.apply_symm_apply] at this
      exact congrArg Subtype.val this
  rw [hbij, quadraticRootResidue_card]

theorem class_physical_root_count_vanish_of_right_rootless {q₀ r₀ m n : ℕ}
    (hq₀ : 0 < q₀) (hm : 0 < m) (hn : 0 < n) (hρ : rho n = 0) (P : Finset ℤ) (F : ℤ → ℂ) :
    classPhysicalRootCount q₀ r₀ P F (m * n) = 0 := by
  unfold classPhysicalRootCount
  apply Finset.sum_eq_zero
  intro l hl
  have hdvd := (Finset.mem_filter.mp hl).2.2
  have hndvd : (n : ℤ) ∣ l ^ 2 + 1 :=
    (by exact_mod_cast (dvd_mul_of_dvd_right (dvd_mul_left n m) q₀ : n ∣ q₀ * (m * n)) :
      (n : ℤ) ∣ ((q₀ * (m * n) : ℕ) : ℤ)).trans hdvd
  have hpos : 0 < rho n := by
    have : (n : ZMod n) = 0 := ZMod.natCast_self n
    have hz : ((l : ZMod n) ^ 2 + 1) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (l ^ 2 + 1) n).mpr hndvd
      simpa using this
    have : NeZero n := ⟨hn.ne'⟩
    have hcard := Fintype.card_pos_iff.mpr (⟨⟨(l : ZMod n), hz⟩⟩ : Nonempty (QuadraticRootResidue n))
    rwa [quadraticRootResidue_card] at hcard
  omega

theorem class_typeii_reference_window_eq_physical {q₀ r₀ k : ℕ}
    (w : 𝓢(ℝ, ℂ)) (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    {x Y : ℝ} (hx : 0 < x) (hXY : x ≤ Y) :
    let P₀ : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
    let F := referencePhysicalWindow w hx (hx.trans_le hXY)
    classSmoothedCount q₀ r₀ w x k - ((x / Y : ℝ) : ℂ) * classSmoothedCount q₀ r₀ w Y k =
      classPhysicalRootCount q₀ r₀ P₀ (fun l => F (l : ℝ)) k := by
  intro P₀ F
  have hY : 0 < Y := hx.trans_le hXY
  have hSup (U : ℝ) (hU : 0 < U) (hUY : U ≤ Y) (n : ℤ) (hn : n ∉ P₀) : w ((n : ℝ) / U) = 0 := by
    by_contra hw
    have hmem := hws hw
    have hlo : (0 : ℝ) ≤ (n : ℝ) := by
      have : U ≤ (n : ℝ) := by simpa using (le_div_iff₀ hU).mp hmem.1
      linarith
    have hhi : (n : ℝ) ≤ 2 * Y := ((div_le_iff₀ hU).mp hmem.2).trans (by linarith)
    apply hn
    refine Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, Int.le_floor.mpr hhi⟩
  have hsc (U : ℝ) (hU : 0 < U) (hUY : U ≤ Y) :
      classSmoothedCount q₀ r₀ w U k =
        ∑ l ∈ P₀.filter (fun l : ℤ => (q₀ : ℤ) ∣ l - (r₀ : ℤ) ∧ ((q₀ * k : ℕ) : ℤ) ∣ l ^ 2 + 1),
          w ((l : ℝ) / U) := by
    unfold classSmoothedCount
    rw [tsum_eq_sum (s := P₀) (fun n hn => by simp [hSup U hU hUY n hn]), Finset.sum_filter]
  rw [hsc x hx hXY, hsc Y hY le_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold classPhysicalRootCount
  apply Finset.sum_congr rfl
  intro l _
  exact (reference_physical_window_apply w hx hY (l : ℝ)).symm

private lemma isClassQuadraticRoot_cast {q₀ a b : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) (ha : q₀ ∣ a) (hb : q₀ ∣ b) (r₀ : ℕ) (z : QuadraticRootResidue a) :
    isClassQuadraticRoot hb r₀ (Equiv.cast (congrArg QuadraticRootResidue hab) z) ↔
      isClassQuadraticRoot ha r₀ z := by
  subst hab; rfl

private lemma sum_classQuadraticRoot_cast {q₀ a b : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) (ha : q₀ ∣ a) (hb : q₀ ∣ b) (r₀ : ℕ) (P : Finset ℤ) (F : ℤ → ℂ) :
    (∑ z : QuadraticRootResidue a, if isClassQuadraticRoot ha r₀ z then typeIIIntegerProgression P F z else 0) =
    (∑ z : QuadraticRootResidue b, if isClassQuadraticRoot hb r₀ z then typeIIIntegerProgression P F z else 0) := by
  subst hab; rfl

theorem class_typeii_gcd_split_scale {q₀ : ℕ} (hq₀ : 0 < q₀) (S' T' : Finset ℕ)
    (hS' : ∀ m ∈ S', 0 < m ∧ m.Coprime q₀) (hT' : ∀ n ∈ T', Squarefree n ∧ n.Coprime q₀) :
    let S'' := S'.image (fun m => q₀ * m)
    let I' := typeIIGcdSplit S' T'
    let I'' := typeIIGcdSplit S'' T'
    typeIIGcdLeft I'' = (typeIIGcdLeft I').image (fun j => (j.1, q₀ * j.2)) ∧
    ∀ j ∈ typeIIGcdLeft I',
      typeIIGcdRight I'' (j.1, q₀ * j.2) = typeIIGcdRight I' j ∧
      typeIILiveRightFiber I'' (j.1, q₀ * j.2) = typeIILiveRightFiber I' j := by
  intro S'' I' I''
  have hcop_gcd (m : ℕ) (n : ℕ) (hn : n.Coprime q₀) : (q₀ * m).gcd n = m.gcd n := by
    rw [Nat.gcd_comm, hn.symm.gcd_mul_left_cancel_right m, Nat.gcd_comm]
  have hmem_I'' (p : TypeIIGcdIndex) :
      p ∈ I'' ↔ ∃ q ∈ I', p = (q.1, q₀ * q.2.1, q.2.2) := by
    unfold I'' I' typeIIGcdSplit
    simp only [Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨m', n⟩, ⟨hm', hn⟩, rfl⟩
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
      have hgcd := hcop_gcd m n (hT' n hn).2
      have hdiv : q₀ * m / m.gcd n = q₀ * (m / m.gcd n) :=
        Nat.mul_div_assoc q₀ (Nat.gcd_dvd_left m n)
      refine ⟨typeIIGcdFactor (m, n), ⟨(m, n), ⟨hm, hn⟩, rfl⟩, ?_⟩
      unfold typeIIGcdFactor
      simp only [hgcd, hdiv]
    · rintro ⟨q, ⟨⟨m, n⟩, ⟨hm, hn⟩, rfl⟩, rfl⟩
      have hgcd := hcop_gcd m n (hT' n hn).2
      have hdiv : q₀ * m / m.gcd n = q₀ * (m / m.gcd n) :=
        Nat.mul_div_assoc q₀ (Nat.gcd_dvd_left m n)
      refine ⟨(q₀ * m, n), ⟨Finset.mem_image.mpr ⟨m, hm, rfl⟩, hn⟩, ?_⟩
      unfold typeIIGcdFactor
      simp only [hgcd, hdiv]
  have hLeft : typeIIGcdLeft I'' = (typeIIGcdLeft I').image (fun j => (j.1, q₀ * j.2)) := by
    ext j
    simp only [typeIIGcdLeft, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (hmem_I'' p).mp hp
      exact ⟨(q.1, q.2.1), ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨j', ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(q.1, q₀ * q.2.1, q.2.2), (hmem_I'' _).mpr ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨hLeft, fun j _ => ?_⟩
  have hRight : typeIIGcdRight I'' (j.1, q₀ * j.2) = typeIIGcdRight I' j := by
    ext n
    simp only [typeii_mem_gcd_right]
    rw [hmem_I'']
    constructor
    · rintro ⟨q, hq, heq⟩
      have ht : j.1 = q.1 := congrArg Prod.fst heq
      have hm : q₀ * j.2 = q₀ * q.2.1 := congrArg (fun x => x.2.1) heq
      have hn : n = q.2.2 := congrArg (fun x => x.2.2) heq
      have hm' : j.2 = q.2.1 := Nat.eq_of_mul_eq_mul_left hq₀ hm
      have hqeq : (j.1, j.2, n) = q := Prod.ext ht (Prod.ext hm' hn)
      rwa [hqeq]
    · intro hq
      exact ⟨(j.1, j.2, n), hq, rfl⟩
  refine ⟨hRight, ?_⟩
  unfold typeIILiveRightFiber
  rw [hRight]

set_option maxHeartbeats 4000000 in
theorem class_typeii_actual_root_second_moment {q₀ r₀ : ℕ} (hq₀ : 0 < q₀) (hroot : q₀ ∣ r₀ ^ 2 + 1)
    (S' T' : Finset ℕ)
    (hS' : ∀ m ∈ S', 0 < m ∧ m.Coprime q₀)
    (hT' : ∀ n ∈ T', Squarefree n ∧ n.Coprime q₀)
    (B : ℕ) (hB : ∀ n ∈ T', n ≤ B)
    (a b : ℕ → ℂ) (P : Finset ℤ) (F : ℤ → ℂ) :
    let S'' := S'.image (fun m => q₀ * m)
    let L' := typeIIGcdLeft (typeIIGcdSplit S' T')
    0 ≤ (typeIIPhysicalSecondMoment S'' T' b P F).re ∧
    ‖∑ m ∈ S', ∑ n ∈ T', a m * b n * classPhysicalRootCount q₀ r₀ P F (m * n)‖ ≤
      Real.sqrt (∑ j ∈ L', (rho (j.2 * j.1 ^ 2) : ℝ) * ‖a (j.2 * j.1)‖ ^ 2) *
        Real.sqrt (typeIIPhysicalSecondMoment S'' T' b P F).re := by
  intro S'' L'
  let I' := typeIIGcdSplit S' T'
  let I'' := typeIIGcdSplit S'' T'
  let L'' := typeIIGcdLeft I''
  obtain ⟨hL_eq, hR_eq⟩ := class_typeii_gcd_split_scale hq₀ S' T' hS' hT'
  have hS'_pos : ∀ m ∈ S', 0 < m := fun m hm => (hS' m hm).1
  have hT'_sq : ∀ n ∈ T', Squarefree n := fun n hn => (hT' n hn).1
  have hS''_pos : ∀ m ∈ S'', 0 < m := by
    intro m hm
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mul_pos hq₀ (hS'_pos m₀ hm₀)
  let J := ↥L'
  let m₁ (j : J) := j.val.2 * j.val.1 ^ 2
  let m (j : J) := q₀ * m₁ j
  let N (j : J) := typeIILiveRightFiber I' j.val
  let Q (j : J) := typeIICompletionModulus B (m j)
  let A (j : J) := a (j.val.2 * j.val.1)
  let B' (j : J) (n : ℕ) := b (n * j.val.1)
  have hJ (j : J) : 0 < j.val.1 ∧ 0 < j.val.2 ∧ (j.val.2 * j.val.1).Coprime q₀ ∧ (m₁ j).Coprime q₀ := by
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp j.property
    have hd := typeii_gcd_split_moment_data hS'_pos hT'_sq hp
    have hcop_m : (p.2.1 * p.1).Coprime q₀ := (hS' (p.2.1 * p.1) hd.2.2.2.1).2
    have hcop_m1 : p.2.1.Coprime q₀ := hcop_m.coprime_dvd_left (dvd_mul_right _ _)
    have hcop_t : p.1.Coprime q₀ := hcop_m.coprime_dvd_left (dvd_mul_left _ _)
    have hcop_sq : (p.2.1 * p.1 ^ 2).Coprime q₀ := hcop_m1.mul_left (hcop_t.pow_left 2)
    dsimp only [m₁]
    rw [← he]
    exact ⟨hd.1, hd.2.1, hcop_m, hcop_sq⟩
  have hQ (j : J) := typeII_completion_modulus_properties B (m j)
  have hLead (j : J) (n : ℕ) (hn : n ∈ typeIIGcdRight I' j.val) :
      0 < n ∧ n * j.val.1 ∈ T' ∧ Squarefree n ∧ (m₁ j).Coprime n ∧ n.Coprime q₀ := by
    have hd := typeii_gcd_split_moment_data hS'_pos hT'_sq ((typeii_mem_gcd_right I' j.val n).1 hn)
    have hnT := hd.2.2.2.2.1
    have hncop := (hT' _ hnT).2.coprime_dvd_left (dvd_mul_right n j.val.1)
    exact ⟨hd.2.2.1, hnT, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2, hncop⟩
  haveI : NeZero q₀ := ⟨hq₀.ne'⟩
  letI (j : J) : NeZero (m₁ j) := ⟨(Nat.mul_pos (hJ j).2.1 (pow_pos (hJ j).1 _)).ne'⟩
  letI (j : J) : NeZero (m j) := ⟨(Nat.mul_pos hq₀ (NeZero.pos (m₁ j))).ne'⟩
  letI (j : J) : NeZero (Q j) := ⟨(hQ j).1.ne_zero⟩
  have hN (j : J) (n : ℕ) (hn : n ∈ N j) : n ∣ Q j := by
    obtain ⟨hnR, hρ⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hnT, hnS, hm1n, hnq⟩ := hLead j n hnR
    have hProd : n ≤ n * j.val.1 := by
      simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ j.val.1 from (hJ j).1)
    have hmn : (m j).Coprime n := hnq.symm.mul_left hm1n
    exact (hQ j).2.2.2 n hnS (hProd.trans (hB _ hnT)) hmn hρ
  let f (j : J) : QuadraticRootResidue (m j * Q j) → ℂ := typeIIProgressionFamily (N j) (hN j) P F (B' j)
  have hDivQ0 (j : J) : q₀ ∣ m j * Q j := (dvd_mul_right q₀ (m₁ j)).trans (dvd_mul_right (m j) (Q j))
  let Z (j : J) : Finset (QuadraticRootResidue (m j * Q j)) :=
    Finset.univ.filter (isClassQuadraticRoot (hDivQ0 j) r₀)
  have hZcard (j : J) : (Z j).card = rho (m₁ j) * rho (Q j) := by
    have hmul_eq : m j * Q j = q₀ * (m₁ j * Q j) := by dsimp [m]; ring
    have hcop_q0Q : q₀.Coprime (Q j) := ((hQ j).2.1.coprime_dvd_left (dvd_mul_right q₀ (m₁ j)))
    have hcop_all : q₀.Coprime (m₁ j * Q j) := (hJ j).2.2.2.symm.mul_right hcop_q0Q
    have hcop_m1Q : (m₁ j).Coprime (Q j) := (hQ j).2.1.coprime_dvd_left (dvd_mul_left (m₁ j) q₀)
    haveI : NeZero (m₁ j * Q j) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    haveI : NeZero (q₀ * (m₁ j * Q j)) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have hcard_eq : (Z j).card =
        (Finset.univ.filter (isClassQuadraticRoot (dvd_mul_right q₀ (m₁ j * Q j)) r₀)).card := by
      let e : QuadraticRootResidue (m j * Q j) ≃ QuadraticRootResidue (q₀ * (m₁ j * Q j)) :=
        Equiv.cast (congrArg QuadraticRootResidue hmul_eq)
      refine Finset.card_bij (fun z _ => e z) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (isClassQuadraticRoot_cast hmul_eq (hDivQ0 j) (dvd_mul_right q₀ (m₁ j * Q j)) r₀ z).mpr
          (Finset.mem_filter.mp hz).2
      · intro y hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have hy' := (Finset.mem_filter.mp hy).2
        have hback := (isClassQuadraticRoot_cast hmul_eq (hDivQ0 j) (dvd_mul_right q₀ (m₁ j * Q j)) r₀ (e.symm y)).mp
        exact hback (by simpa [e] using hy')
    rw [hcard_eq, class_quadratic_roots_card_eq_rho hcop_all hroot,
      rho_mul (NeZero.pos (m₁ j)) (NeZero.pos (Q j)) hcop_m1Q]
  have hCompletion (j : J) :
      (∑ n ∈ N j, B' j n * classPhysicalRootCount q₀ r₀ P F (m₁ j * n)) =
        (∑ z ∈ Z j, f j z) / (rho (Q j) : ℂ) := by
    letI (n : ↥(N j)) : NeZero n.val := ⟨(Nat.pos_of_dvd_of_pos (hN j n.val n.property) (NeZero.pos (Q j))).ne'⟩
    letI (n : ↥(N j)) : NeZero (m j * n.val) := ⟨mul_ne_zero (NeZero.ne (m j)) (NeZero.ne n.val)⟩
    letI (n : ↥(N j)) : NeZero (q₀ * (m₁ j * n.val)) := ⟨by
      have : q₀ * (m₁ j * n.val) = m j * n.val := by dsimp [m]; ring
      rw [this]; exact NeZero.ne _⟩
    let G_n (n : ↥(N j)) (z : QuadraticRootResidue (m j * n.val)) : ℂ :=
      if isClassQuadraticRoot ((dvd_mul_right q₀ (m₁ j)).trans (dvd_mul_right (m j) n.val)) r₀ z
      then typeIIIntegerProgression P F z else 0
    have hCRT := typeII_squarefree_crt_completion (m := m j) (Q := Q j)
      (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (N j) (hN j) (B' j) G_n
    have hLHS : (∑ n ∈ N j, B' j n * classPhysicalRootCount q₀ r₀ P F (m₁ j * n)) =
        ∑ n : ↥(N j), B' j n.val * ∑ z : QuadraticRootResidue (m j * n.val), G_n n z := by
      rw [← (N j).sum_coe_sort (fun n => B' j n * classPhysicalRootCount q₀ r₀ P F (m₁ j * n))]
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      have hmul : m j * n.val = q₀ * (m₁ j * n.val) := by dsimp [m]; ring
      rw [← class_integer_sum_over_root_classes (q₀ := q₀) (r₀ := r₀) (k := m₁ j * n.val) P F,
          Finset.sum_filter]
      exact (sum_classQuadraticRoot_cast hmul
        ((dvd_mul_right q₀ (m₁ j)).trans (dvd_mul_right (m j) n.val))
        (dvd_mul_right q₀ (m₁ j * n.val)) r₀ P F).symm
    have hRHS : (∑ z : QuadraticRootResidue (m j * Q j),
        ∑ n : ↥(N j), B' j n.val * (rho n.val : ℂ) *
          G_n n (restrictQuadraticRoot (Nat.mul_dvd_mul_left (m j) (hN j n.val n.property)) z)) =
        ∑ z ∈ Z j, f j z := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : isClassQuadraticRoot (hDivQ0 j) r₀ z
      · rw [ite_eq_left hz]
        unfold f typeIIProgressionFamily
        apply Finset.sum_congr rfl
        intro n _
        have hres : isClassQuadraticRoot ((dvd_mul_right q₀ (m₁ j)).trans (dvd_mul_right (m j) n.val)) r₀
            (restrictQuadraticRoot (Nat.mul_dvd_mul_left (m j) (hN j n.val n.property)) z) :=
          (isClassQuadraticRoot_restrict _ _ r₀ z).mpr hz
        simp only [G_n, ite_eq_left hres]
      · rw [ite_eq_right hz]
        apply Finset.sum_eq_zero
        intro n _
        have hres : ¬ isClassQuadraticRoot ((dvd_mul_right q₀ (m₁ j)).trans (dvd_mul_right (m j) n.val)) r₀
            (restrictQuadraticRoot (Nat.mul_dvd_mul_left (m j) (hN j n.val n.property)) z) := by
          rwa [isClassQuadraticRoot_restrict]
        simp only [G_n, ite_eq_right hres, mul_zero]
    rw [hLHS, hCRT, hRHS]
  have hBilinEq :
      (∑ m₀ ∈ S', ∑ n ∈ T', a m₀ * b n * classPhysicalRootCount q₀ r₀ P F (m₀ * n)) =
      ∑ j : J, A j * (∑ z ∈ Z j, f j z) / (rho (Q j) : ℂ) := by
    rw [typeii_sum_dyadic_rectangle_split_gcd S' T' a b (classPhysicalRootCount q₀ r₀ P F)]
    rw [← L'.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc, ← hCompletion j, Finset.mul_sum]
    symm
    simp only [A, B', m₁, ← mul_assoc]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hNot => ?_)
    have hZ0 : rho n = 0 := Classical.not_not.mp (fun h => hNot (Finset.mem_filter.mpr ⟨hn, h⟩))
    rw [class_physical_root_count_vanish_of_right_rootless hq₀ (NeZero.pos (m₁ j)) (hLead j n hn).1 hZ0,
      mul_zero]
  -- Cauchy-Schwarz over (j, z ∈ Z j)
  let rowFull (j : J) : ℝ := (∑ z : QuadraticRootResidue (m j * Q j), ‖f j z‖ ^ 2) / (rho (Q j) : ℝ)
  let rowSub (j : J) : ℝ := (∑ z ∈ Z j, ‖f j z‖ ^ 2) / (rho (Q j) : ℝ)
  have hSub_le (j : J) : rowSub j ≤ rowFull j := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hRowFull_nn (j : J) : 0 ≤ rowFull j :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hRowFull_eq : (∑ j : J, rowFull j) = (typeIIPhysicalSecondMoment S'' T' b P F).re := by
    have hRe (j : J) : rowFull j =
        (∑ n ∈ N j, ∑ n' ∈ N j, B' j n * conj (B' j n') * (rho (n.gcd n') : ℂ) *
          typeIIIntegerCrossPair (m j) n n' P P F F).re :=
      typeii_crt_progression_second_moment (m := m j) (Q := Q j)
        (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (N j) (hN j) P F (B' j)
    have hInj : Set.InjOn (fun j : ℕ × ℕ => (j.1, q₀ * j.2)) (L' : Set (ℕ × ℕ)) := by
      intro x _ y _ h
      dsimp only at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hq₀ h2)
    unfold typeIIPhysicalSecondMoment
    rw [Complex.re_sum]
    change (∑ j : J, rowFull j) = ∑ j ∈ L'', (∑ n ∈ typeIILiveRightFiber I'' j, ∑ n' ∈ typeIILiveRightFiber I'' j,
      b (n * j.1) * conj (b (n' * j.1)) * (rho (n.gcd n') : ℂ) *
        typeIIIntegerCrossPair (j.2 * j.1 ^ 2) n n' P P F F).re
    dsimp only [L'', I'', S'']
    rw [hL_eq, Finset.sum_image hInj, ← L'.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    rw [hRe j, (hR_eq j.val j.property).2]
    have hm_eq : q₀ * j.val.2 * j.val.1 ^ 2 = m j := by dsimp [m, m₁]; ring
    simp only [hm_eq, N, B']
    rfl
  have hR_nn : 0 ≤ (typeIIPhysicalSecondMoment S'' T' b P F).re := by
    rw [← hRowFull_eq]
    exact Finset.sum_nonneg fun j _ => hRowFull_nn j
  refine ⟨hR_nn, ?_⟩
  rw [hBilinEq]
  have hTermCS (j : J) :
      ‖A j * (∑ z ∈ Z j, f j z) / (rho (Q j) : ℂ)‖ ≤
        Real.sqrt ((rho (m₁ j) : ℝ) * ‖A j‖ ^ 2) * Real.sqrt (rowSub j) := by
    have hρQ_pos : (0 : ℝ) < (rho (Q j) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hQ j).2.2.1
    rw [norm_div, norm_mul, Complex.norm_natCast]
    have hInner : ‖∑ z ∈ Z j, f j z‖ ≤ Real.sqrt ((Z j).card : ℝ) * Real.sqrt (∑ z ∈ Z j, ‖f j z‖ ^ 2) := by
      have h1 := norm_sum_le (Z j) (f j)
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Z j) (fun _ => (1 : ℝ)) (fun z => ‖f j z‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      exact h1.trans h2
    calc ‖A j‖ * ‖∑ z ∈ Z j, f j z‖ / (rho (Q j) : ℝ)
        ≤ ‖A j‖ * (Real.sqrt ((Z j).card : ℝ) * Real.sqrt (∑ z ∈ Z j, ‖f j z‖ ^ 2)) / (rho (Q j) : ℝ) := by
          gcongr
      _ = Real.sqrt ((rho (m₁ j) : ℝ) * ‖A j‖ ^ 2) * Real.sqrt (rowSub j) := by
          rw [hZcard j, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
              Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _),
              Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hq : Real.sqrt (rho (Q j) : ℝ) / (rho (Q j) : ℝ) = 1 / Real.sqrt (rho (Q j) : ℝ) := by
            rw [div_eq_div_iff hρQ_pos.ne' (Real.sqrt_pos.mpr hρQ_pos).ne', one_mul, Real.mul_self_sqrt hρQ_pos.le]
          calc ‖A j‖ * (Real.sqrt (rho (m₁ j) : ℝ) * Real.sqrt (rho (Q j) : ℝ) * Real.sqrt (∑ z ∈ Z j, ‖f j z‖ ^ 2)) / (rho (Q j) : ℝ)
              = (Real.sqrt (rho (m₁ j) : ℝ) * ‖A j‖) * (Real.sqrt (∑ z ∈ Z j, ‖f j z‖ ^ 2) * (Real.sqrt (rho (Q j) : ℝ) / (rho (Q j) : ℝ))) := by ring
            _ = (Real.sqrt (rho (m₁ j) : ℝ) * ‖A j‖) * (Real.sqrt (∑ z ∈ Z j, ‖f j z‖ ^ 2) / Real.sqrt (rho (Q j) : ℝ)) := by rw [hq]; ring
  have hOuter :
      ‖∑ j : J, A j * (∑ z ∈ Z j, f j z) / (rho (Q j) : ℂ)‖ ≤
        Real.sqrt (∑ j : J, (rho (m₁ j) : ℝ) * ‖A j‖ ^ 2) * Real.sqrt (∑ j : J, rowSub j) := by
    calc _ ≤ ∑ j : J, ‖A j * (∑ z ∈ Z j, f j z) / (rho (Q j) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ j : J, Real.sqrt ((rho (m₁ j) : ℝ) * ‖A j‖ ^ 2) * Real.sqrt (rowSub j) :=
          Finset.sum_le_sum fun j _ => hTermCS j
      _ ≤ Real.sqrt (∑ j : J, (Real.sqrt ((rho (m₁ j) : ℝ) * ‖A j‖ ^ 2)) ^ 2) *
          Real.sqrt (∑ j : J, (Real.sqrt (rowSub j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by
          congr 2
          · apply Finset.sum_congr rfl; intro j _
            exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          · apply Finset.sum_congr rfl; intro j _
            exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  refine hOuter.trans ?_
  have hLeftEq : (∑ j : J, (rho (m₁ j) : ℝ) * ‖A j‖ ^ 2) =
      ∑ j ∈ L', (rho (j.2 * j.1 ^ 2) : ℝ) * ‖a (j.2 * j.1)‖ ^ 2 :=
    L'.sum_coe_sort (fun j => (rho (j.2 * j.1 ^ 2) : ℝ) * ‖a (j.2 * j.1)‖ ^ 2)
  rw [hLeftEq]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← hRowFull_eq]
  exact Finset.sum_le_sum fun j _ => hSub_le j

/-! ## Uniform class-restricted Type II power saving -/

set_option maxHeartbeats 5000000 in
theorem class_uniform_typeII_power {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (w : 𝓢(ℝ, ℂ)) (hwr : ∀ t, (w t).im = 0)
    (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop, ∀ d₀ r₀_in : ℕ, 1 ≤ d₀ → (d₀ : ℝ) ≤ Real.log (2 + x) →
      r₀_in < d₀ ^ 2 → d₀ ^ 2 ∣ r₀_in ^ 2 + 1 →
      let q₀ := classMod d₀
      let r₀ := classRoot d₀ r₀_in
      FundamentalSourceTypeII (fun k => (((q₀ : ℝ) * hybridClassError q₀ r₀ w x k : ℝ) : ℂ))
        x ν 1 (x ^ (1 - ν / 16)) := by
  let ψ := typeIICofactorBump
  have hψs : Function.support ψ ⊆ Icc 1 2 := typeii_cofactor_bump_properties.2.1.trans Ioo_subset_Icc_self
  obtain ⟨C, hC, hLeft⟩ := typeii_actual_first_moment_power hν
  obtain ⟨D, hD, hRight⟩ := typeii_smoothed_second_moment_power w hwr hws ψ
    typeii_cofactor_bump_properties.1 hψs zero_le_one typeii_cofactor_bump_norm_le_one hν (hν'.trans (by norm_num))
  obtain ⟨A, hA, hCover⟩ := class_typeii_actual_second_moment_smoothed_cover
  let K := 8 * A * D
  let U := Real.sqrt C * (Real.sqrt K + Real.sqrt K)
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let C_main := 2 * U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ))
  have hC_main : 0 ≤ C_main := by unfold C_main; positivity
  -- Poisson tail exponent
  let τ := ν / 16
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨A_pois, hA_pois⟩ := exists_nat_ge (12 / τ)
  have hA_pois' : 12 ≤ τ * ((A_pois + 1 : ℕ) : ℝ) := by
    have h1 := (div_le_iff₀ hτ).mp hA_pois
    push_cast
    nlinarith [hτ]
  let B_pois := shortPoissonConstant w A_pois
  have hB_pois : 0 ≤ B_pois := shortPoissonConstant_nonneg w A_pois
  -- Divisor bound for Poisson tail
  obtain ⟨Kdiv, hKdiv, hDiv⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlog2_small : ∀ᶠ x : ℝ in atTop, 2 * (Real.log (2 + x)) ^ 2 ≤ x ^ (ν / 32) := by
    have h0 : Tendsto (fun x : ℝ => (Real.log (2 + x)) ^ 2 / x ^ (ν / 32)) atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_atTop (show 0 < (ν / 32) / 2 by positivity)).tendsto_div_nhds_zero.comp
        (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
      have h2 := h1.pow 2
      rw [zero_pow (by norm_num)] at h2
      have hratio : Tendsto (fun x : ℝ => ((2 + x) / x) ^ (ν / 32)) atTop (nhds 1) := by
        have hlin : Tendsto (fun x : ℝ => (2 + x) / x) atTop (nhds 1) := by
          have := (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
          rw [zero_add] at this
          refine this.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => ?_)
          dsimp only [id_eq]
          field_simp [hx.ne']
        have hcomp := (Real.continuousAt_rpow_const 1 (ν / 32) (Or.inl one_ne_zero)).tendsto.comp hlin
        simpa only [Function.comp_def, Real.one_rpow] using hcomp
      have h3 := h2.mul hratio
      rw [zero_mul] at h3
      refine h3.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => ?_)
      dsimp only [Function.comp_apply, id_eq]
      rw [div_pow, ← Real.rpow_mul_natCast (by linarith), Real.div_rpow (by linarith) hx.le]
      have hexp : (ν / 32) / 2 * ((2 : ℕ) : ℝ) = ν / 32 := by push_cast; ring
      rw [hexp]
      field_simp [(Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 + x) (ν / 32)).ne',
                  (Real.rpow_pos_of_pos hx (ν / 32)).ne']
    filter_upwards [eventually_gt_atTop (0 : ℝ), h0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hlt
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos hx _)).mp hlt
    linarith
  have hBig_x : ∀ᶠ x : ℝ in atTop,
      (5 / 4 : ℝ) * (2 * (Real.log (2 + x)) ^ 2) * (2 * x) ^ (1 - ν) ≤ x ∧
      (8 / 3 : ℝ) * x ^ (ν / 16) ≤ (2 * x) ^ ν ∧
      2 * (2 * (Real.log (2 + x)) ^ 2) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) ∧
      (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1) * x ^ (-(ν / 32)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (10 : ℝ), hlog2_small,
      (tendsto_rpow_atTop (show 0 < ν / 2 by positivity)).eventually_ge_atTop (100 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (100 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 32 by positivity)).eventually_ge_atTop
        (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1)]
      with x hx10 hlog2 h100ν h100half hCbig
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
    · calc 2 * (2 * (Real.log (2 + x)) ^ 2) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16)
          = 8 * (2 * (Real.log (2 + x)) ^ 2) * x ^ (2 : ℕ) * x ^ (ν / 16) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * x ^ (ν / 32) * x ^ ((2 : ℕ) : ℝ) * x ^ (ν / 16) := by
            rw [Real.rpow_natCast]
            have : (8 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by linarith
            gcongr
        _ = x ^ (1 / 2 + ν / 32 + 2 + ν / 16) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; push_cast; rfl
        _ ≤ x ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
        _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    · have h1 := mul_le_mul_of_nonneg_right hCbig (Real.rpow_nonneg hx0.le (-(ν / 32)))
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at h1
      exact h1
  filter_upwards [eventually_ge_atTop (10 : ℝ), hLeft, hRight, hlog2_small, hBig_x]
    with x hx10 hL_ev hR_ev hlog2 hBig
  intro d₀ r₀_in hd₀ hd₀_log hr₀_in hroot q₀ r₀
  intro M N hN hNM hMN α β hαl hβu S T hS hT a b ha hb
  obtain ⟨hMx_big, hN_big, hY3_big, hK_step⟩ := hBig
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hM : 1 ≤ M := hN.trans hNM
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hq0_ge2 : 2 ≤ q₀ := by dsimp [q₀, classMod]; nlinarith
  have hq0_pos : 0 < q₀ := by omega
  have hq0_Rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
  have hq0_Rge2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0_ge2
  have hr₀_lt : r₀ < q₀ := classRoot_lt hr₀_in
  have hqroot : q₀ ∣ r₀ ^ 2 + 1 := classMod_dvd_classRoot_sq_add_one hroot
  have hq0_le : (q₀ : ℝ) ≤ 2 * (Real.log (2 + x)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d₀) hd₀_log 2
    have hcast : (q₀ : ℝ) = 2 * (d₀ : ℝ) ^ 2 := by dsimp [q₀, classMod]; push_cast; ring
    linarith
  -- Exponent inequalities from α, β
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
    have : (1 : ℝ) ≤ (5 / 4 : ℝ) * (2 * (Real.log (2 + x)) ^ 2) := by
      have : (2 : ℝ) ≤ 2 * (Real.log (2 + x)) ^ 2 := hq0_Rge2.trans hq0_le
      linarith
    calc M ≤ (2 * x) ^ (1 - ν) := hM_le_pow
      _ ≤ (5 / 4 : ℝ) * (2 * (Real.log (2 + x)) ^ 2) * (2 * x) ^ (1 - ν) :=
          le_mul_of_one_le_left (Real.rpow_nonneg h2x0.le _) this
      _ ≤ x := hMx_big
  have hNx : N ≤ x := hNM.trans hMx
  -- Filter S, T to coprime to q₀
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
      (∑ m ∈ S, ∑ n ∈ T, a m * b n * (((q₀ : ℝ) * hybridClassError q₀ r₀ w x (m * n) : ℝ) : ℂ)) =
      (q₀ : ℂ) * ∑ m ∈ S', ∑ n ∈ T', a m * b n * (hybridClassError q₀ r₀ w x (m * n) : ℂ) := by
    rw [Finset.mul_sum]
    have h1 : (∑ m ∈ S, ∑ n ∈ T, a m * b n * (((q₀ : ℝ) * hybridClassError q₀ r₀ w x (m * n) : ℝ) : ℂ)) =
        ∑ m ∈ S', ∑ n ∈ T', a m * b n * (((q₀ : ℝ) * hybridClassError q₀ r₀ w x (m * n) : ℝ) : ℂ) := by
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
          rw [hybridClassError_eq_zero_of_not_coprime w x hncop, mul_zero, Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right hm]
        apply Finset.sum_eq_zero
        intro n _
        have hncop : ¬ (m * n).Coprime q₀ := fun hc => hm (hc.coprime_dvd_left (dvd_mul_right m n))
        rw [hybridClassError_eq_zero_of_not_coprime w x hncop, mul_zero, Complex.ofReal_zero, mul_zero]
    rw [h1]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast; ring
  rw [hDrop_sum, norm_mul, Complex.norm_natCast]
  -- Define shifted scale M' = q₀ * M and reference scale Y = 2 * M' * N * x^(ν/16)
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
      _ ≤ 2 * (2 * (Real.log (2 + x)) ^ 2) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16) := by gcongr
      _ ≤ x ^ (3 : ℕ) := hY3_big
  let P₀ : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let F := referencePhysicalWindow w hx0 hY0
  let G (l : ℤ) := F (l : ℝ)
  let B := ⌊2 * N⌋₊
  have hTB (n : ℕ) (hn : n ∈ T') : n ≤ B := Nat.le_floor (hT'_mem n hn).2
  -- Split hybridClassError into physical reference count + Poisson tail
  have hDiscSplit (m : ℕ) (hm : m ∈ S') (n : ℕ) (hn : n ∈ T') :
      (hybridClassError q₀ r₀ w x (m * n) : ℂ) =
        classPhysicalRootCount q₀ r₀ P₀ G (m * n) +
          ((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ w Y (m * n) := by
    have hmn_pos : 0 < m * n := Nat.mul_pos (hS'_data m hm).1 (Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero)
    have hmn_cop : (m * n).Coprime q₀ := (hS'_data m hm).2.mul_left (hT'_data n hn).2
    have hre := hybridClassError_eq_discrepancy_re_of_coprime hq0_pos hmn_pos hr₀_lt hqroot hmn_cop w hwr x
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
  -- Bound main physical bilinear sum using Cauchy-Schwarz + smoothed second moment at (M', N)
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
          _ ≤ (5 / 4 : ℝ) * (2 * (Real.log (2 + x)) ^ 2) * (2 * x) ^ (1 - ν) := by gcongr; exact hc.2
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
    obtain ⟨hR₀, hCS⟩ := class_typeii_actual_root_second_moment hq0_pos hqroot S' T' hS'_data hT'_data B hTB a b P₀ G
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
  -- Bound Poisson tail sum z_tail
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
          (hDiv m hm_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by norm_num)) hKdiv.le)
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
              rw [Real.rpow_neg hx0.le]; field_simp [hM'0.ne', hN0.ne', (Real.rpow_pos_of_pos hx0 (ν / 16)).ne']
              ring
      have hpow_le : (((q₀ * (m * n) : ℕ) : ℝ) / Y) ^ (A_pois + 1) ≤ (2 : ℝ) ^ (A_pois + 1) * x ^ (-12 : ℝ) := by
        calc _ ≤ (2 * x ^ (-τ)) ^ (A_pois + 1) := pow_le_pow_left₀ (by positivity) hrat _
          _ = (2 : ℝ) ^ (A_pois + 1) * x ^ (-(τ * ((A_pois + 1 : ℕ) : ℝ))) := by
              rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (A_pois + 1) * x ^ (-12 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hA_pois'])) (by positivity)
      have hdisc := classSmoothedDiscrepancy_short_le hq0_pos hmn_pos hr₀_lt w A_pois hY0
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
  -- Combine q₀ * (‖z_main‖ + ‖z_tail‖)
  calc (q₀ : ℝ) * ‖∑ m ∈ S', ∑ n ∈ T', a m * b n * (hybridClassError q₀ r₀ w x (m * n) : ℂ)‖
      = (q₀ : ℝ) * ‖z_main + z_tail‖ := by rw [hSum_split]
    _ ≤ (q₀ : ℝ) * (‖z_main‖ + ‖z_tail‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hq0_Rpos.le
    _ ≤ x ^ (ν / 32) * ((C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1) * x ^ (1 - ν / 8)) := by
        have hq0_pow : (q₀ : ℝ) ≤ x ^ (ν / 32) := hq0_le.trans hlog2
        have hsum_bd : ‖z_main‖ + ‖z_tail‖ ≤
            (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1) * x ^ (1 - ν / 8) := by
          have := add_le_add hMain_bd hTail_bd
          nlinarith [Real.rpow_pos_of_pos hx0 (1 - ν / 8)]
        exact mul_le_mul hq0_pow hsum_bd (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.rpow_nonneg hx0.le _)
    _ = ((C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1) * x ^ (-(ν / 32))) *
          x ^ (1 - ν / 16) := by
        have heq : x ^ (ν / 32) * x ^ (1 - ν / 8) = x ^ (-(ν / 32)) * x ^ (1 - ν / 16) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
        calc _ = (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1) *
                  (x ^ (ν / 32) * x ^ (1 - ν / 8)) := by ring
          _ = _ := by rw [heq]; ring
    _ ≤ 1 * x ^ (1 - ν / 16) := mul_le_mul_of_nonneg_right hK_step (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - ν / 16) := one_mul _

end Conjectures.QuadraticPrimes.RedAForcedTypeIIWrap
end

/-! === Part6_FinalTheorem.lean === -/

section

open scoped BigOperators Classical SchwartzMap Topology
open Finset Filter Set MeasureTheory
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedAForcedTypeIIWrap

namespace Conjectures.QuadraticPrimes.RedAForcedFinal

def classValidPair (x : ℝ) (d r_in : ℕ) : Prop :=
  1 ≤ d ∧ (d : ℝ) ≤ Real.log (2 + x) ∧ r_in < d ^ 2 ∧ d ^ 2 ∣ r_in ^ 2 + 1

theorem classValidPair_one_zero {x : ℝ} (hx : 10 ≤ x) : classValidPair x 1 0 := by
  refine ⟨le_rfl, ?_, by norm_num, by norm_num⟩
  have h1 : Real.exp 1 ≤ 2 + x := by linarith [Real.exp_one_lt_d9]
  simpa using (Real.le_log_iff_exp_le (by linarith)).mpr h1

def classHybridScaled (d r_in : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if 0 < x then (classMod d : ℝ) * hybridClassCount (classMod d) (classRoot d r_in) fixedWindow x k else 0

theorem classHybridScaled_nonneg (d r_in : ℕ) (x : ℝ) (k : ℕ) : 0 ≤ classHybridScaled d r_in x k := by
  unfold classHybridScaled
  split_ifs with hx
  · apply mul_nonneg (Nat.cast_nonneg _)
    unfold hybridClassCount
    split_ifs with hcop
    · unfold classSmoothedCount
      rw [Complex.re_tsum (classSmoothedCount_summable _ _ fixedWindow hx k)]
      apply tsum_nonneg
      intro n
      split_ifs
      · exact (fixedWindow_re_mem_unit _).1
      · exact le_rfl
    · have hI : 0 ≤ ∫ t : ℝ, (fixedWindow t).re := (fixedIntegral_bounds.1.trans' (by norm_num))
      unfold classMainScale
      exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hI hx.le) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem classHybridScaled_vanish {d r_in : ℕ} (hd : 1 ≤ d) (x : ℝ) {u p : ℕ}
    (hp : p.Prime) (hdu : p ∣ u) (hZero : rootSievePrimeDensity p = 0) :
    classHybridScaled d r_in x u = 0 := by
  have hρp0 : rho p = 0 := by
    unfold rootSievePrimeDensity at hZero
    have hpR : (p : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (rho p : ℝ) = 0 := (div_eq_zero_iff.mp hZero).resolve_right hpR
    exact_mod_cast h1
  unfold classHybridScaled
  split_ifs with hx
  · have hq₀ : 0 < classMod d := by unfold classMod; nlinarith
    have hhc0 : hybridClassCount (classMod d) (classRoot d r_in) fixedWindow x u = 0 := by
      unfold hybridClassCount
      split_ifs with hcop
      · suffices hsc : classSmoothedCount (classMod d) (classRoot d r_in) fixedWindow x u = 0 by
          rw [hsc, Complex.zero_re]
        unfold classSmoothedCount
        have hz (n : ℤ) :
            (if (classMod d : ℤ) ∣ n - (classRoot d r_in : ℤ) ∧ ((classMod d * u : ℕ) : ℤ) ∣ n ^ 2 + 1
              then fixedWindow ((n : ℝ) / x) else 0) = 0 := by
          rw [ite_eq_right]
          rintro ⟨_, hdvd⟩
          have hp_dvd : (p : ℤ) ∣ n ^ 2 + 1 :=
            (by exact_mod_cast (hdu.trans (dvd_mul_left u (classMod d))) : (p : ℤ) ∣ ((classMod d * u : ℕ) : ℤ)).trans hdvd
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
    rw [hhc0, mul_zero]
  · rfl

theorem classHybridScaled_error_eq {d r_in : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    classHybridScaled d r_in x k - (fixedIntegral * x) * (rho k : ℝ) / (k : ℝ) =
      (classMod d : ℝ) * hybridClassError (classMod d) (classRoot d r_in) fixedWindow x k := by
  have hq0_pos : 0 < classMod d := by unfold classMod; nlinarith
  have hq0_ne : (classMod d : ℝ) ≠ 0 := by exact_mod_cast hq0_pos.ne'
  unfold classHybridScaled
  rw [ite_eq_left hx]
  unfold hybridClassError hybridClassCount classMainScale fixedIntegral
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hncop : ¬ (0 : ℕ).Coprime (classMod d) := by
      have hge2 : 2 ≤ classMod d := by unfold classMod; nlinarith
      intro h
      have := h.gcd_eq_one
      simp at this
      omega
    simp [hncop]
  · have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    by_cases hcop : k.Coprime (classMod d)
    · simp only [ite_eq_left hcop]
      field_simp [hq0_ne, hk_ne]
    · simp only [ite_eq_right hcop]
      field_simp [hq0_ne, hk_ne]

theorem class_uniform_three_bands_and_strip :
    ∀ᶠ x : ℕ in atTop, ∀ d r_in : ℕ, classValidPair (x : ℝ) d r_in →
      let q₀ := classMod d
      let r₀ := classRoot d r_in
      let M := fixedIntegral * (x : ℝ) * Real.log (x : ℝ)
      let c := (x : ℝ) ^ (132301 / 100000 : ℝ)
      (∑ p ∈ (Finset.Ioc ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ x).filter Nat.Prime,
        ((q₀ : ℝ) * (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) p).re) * Real.log (p : ℝ)) ≤
        (1 / 1000000) * M ∧
      (∑ p ∈ LpfBaselineRootPhases.primeModuli x (fun p => (p : ℝ) ≤ c),
        classHybridScaled d r_in (x : ℝ) p * Real.log (p : ℝ)) ≤ (1 - 1 / 20000) * M := by
  let r : ℝ := 1001 / 1000
  let ν : ℝ := 1 / (10 : ℝ) ^ 20
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r ^ 2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  have hν' : ν ≤ 1 / (10 : ℝ) ^ 20 := le_rfl
  have hν100 : ν ≤ 1 / 100 := by norm_num [ν]
  have hd_pos : 0 < ν / 16 := by positivity
  have hI_pos : 0 < fixedIntegral := lt_of_lt_of_le (by norm_num) fixedIntegral_bounds.1
  have hSave : ∀ᶠ x : ℕ in atTop, (3170 : ℝ) / 100000 < endpointRecursiveBlockSaving r x :=
    recursive_grid_logarithmic_blocks_eventually_lower hr recursive_grid_sum_unscaled
  have hws : Function.support (fixedWindow : ℝ → ℂ) ⊆ Icc 1 2 :=
    fixedWindow_support.trans Ioc_subset_Icc_self
  have hTypeI_all := class_uniform_typeI_power hr hr₂ hν hν100 fixedWindow fixedWindow_im hws
  have hTypeII_all := class_uniform_typeII_power hν hν100 fixedWindow fixedWindow_im hws
  -- First prove the uniform bound with classHybridScaled in both conjuncts via Skolem diagonalization!
  let Good (x : ℕ) (d r_in : ℕ) : Prop :=
    let M := fixedIntegral * (x : ℝ) * Real.log (x : ℝ)
    let c := (x : ℝ) ^ (132301 / 100000 : ℝ)
    (∑ p ∈ (Finset.Ioc ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ x).filter Nat.Prime,
      classHybridScaled d r_in (x : ℝ) p * Real.log (p : ℝ)) ≤ (1 / 1000000) * M ∧
    (∑ p ∈ LpfBaselineRootPhases.primeModuli x (fun p => (p : ℝ) ≤ c),
      classHybridScaled d r_in (x : ℝ) p * Real.log (p : ℝ)) ≤ (1 - 1 / 20000) * M
  have hUnifGood : ∀ᶠ x : ℕ in atTop, ∀ d r_in : ℕ, classValidPair (x : ℝ) d r_in → Good x d r_in := by
    by_contra hNot
    rw [Filter.not_eventually] at hNot
    -- For each real x, choose a bad valid pair if x = (n : ℝ) for a bad n, else (1, 0)
    let isBadNat (n : ℕ) : Prop := ∃ d r_in : ℕ, classValidPair (n : ℝ) d r_in ∧ ¬ Good n d r_in
    let pickPair (x : ℝ) : ℕ × ℕ :=
      if h : ∃ n : ℕ, (n : ℝ) = x ∧ isBadNat n then
        let n := Classical.choose h
        let hn : isBadNat n := (Classical.choose_spec h).2
        let d := Classical.choose hn
        let r_in := Classical.choose (Classical.choose_spec hn)
        (d, r_in)
      else (1, 0)
    have hPickValid {x : ℝ} (hx : 10 ≤ x) : classValidPair x (pickPair x).1 (pickPair x).2 := by
      unfold pickPair
      split_ifs with h
      · have hspec := Classical.choose_spec h
        have hd_spec := Classical.choose_spec hspec.2
        have hr_spec := Classical.choose_spec hd_spec
        exact Eq.subst (motive := fun y => classValidPair y _ _) hspec.1 hr_spec.1
      · exact classValidPair_one_zero hx
    have hPickDPos (x : ℝ) : 1 ≤ (pickPair x).1 := by
      unfold pickPair
      split_ifs with h
      · have hspec := Classical.choose_spec h
        have hd_spec := Classical.choose_spec hspec.2
        have hr_spec := Classical.choose_spec hd_spec
        exact hr_spec.1.1
      · exact le_rfl
    let fam : AbsCountFamily := {
      val := fun x k => classHybridScaled (pickPair x).1 (pickPair x).2 x k
      mass := fixedIntegral
      nonneg := fun x k => classHybridScaled_nonneg _ _ x k
      vanish := fun x _ _ hp hd hZ => classHybridScaled_vanish (hPickDPos x) x hp hd hZ
    }
    have hFamTI : ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
        abs_smoothRootTypeIDiscrepancy fam x r P (fam.mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - ν / 16) := by
      filter_upwards [eventually_ge_atTop (10 : ℝ), hTypeI_all] with x hx10 hTI
      intro P hPl hPh
      have hv := hPickValid hx10
      have h1 := hTI (pickPair x).1 (pickPair x).2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 P hPl hPh
      refine le_trans ?_ h1
      unfold abs_smoothRootTypeIDiscrepancy
      apply le_of_eq
      apply Finset.sum_congr rfl; intro d _
      apply congrArg abs
      apply Finset.sum_congr rfl; intro k _
      have herr := classHybridScaled_error_eq (r_in := (pickPair x).2) hv.1 (by linarith : (0 : ℝ) < x) k
      dsimp only [fam]
      rw [herr]
    have hFamTII : ∀ᶠ x : ℝ in atTop,
        FundamentalSourceTypeII (fun k => (abs_realRootWindowError fam x (fam.mass * x) k : ℂ))
          x ν 1 (x ^ (1 - ν / 16)) := by
      filter_upwards [eventually_ge_atTop (10 : ℝ), hTypeII_all] with x hx10 hTII
      have hv := hPickValid hx10
      have h1 := hTII (pickPair x).1 (pickPair x).2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      have hEq : (fun k => (abs_realRootWindowError fam x (fam.mass * x) k : ℂ)) =
          (fun k => (((classMod (pickPair x).1 : ℝ) *
            hybridClassError (classMod (pickPair x).1) (classRoot (pickPair x).1 (pickPair x).2)
              fixedWindow x k : ℝ) : ℂ)) := by
        funext k
        unfold abs_realRootWindowError
        dsimp only [fam]
        rw [classHybridScaled_error_eq hv.1 (by linarith : (0 : ℝ) < x) k]
      rwa [hEq]
    have hFamGood := abs_three_bands_and_strip_of_power fam hI_pos hr hr₂ hν hν' hd_pos hSave hFamTI hFamTII
    have hBoth := hNot.and_eventually hFamGood
    obtain ⟨n, hnBad, hnGood⟩ := hBoth.exists
    push Not at hnBad
    obtain ⟨d_b, r_b, hvb, hnotGood⟩ := hnBad
    have hEx : ∃ m : ℕ, (m : ℝ) = (n : ℝ) ∧ isBadNat m := ⟨n, rfl, d_b, r_b, hvb, hnotGood⟩
    have hPickSpec : ¬ Good n (pickPair (n : ℝ)).1 (pickPair (n : ℝ)).2 := by
      unfold pickPair
      rw [dite_eq_left hEx]
      have hspec := Classical.choose_spec hEx
      have hm_eq : Classical.choose hEx = n := by exact_mod_cast hspec.1
      have hd_spec := Classical.choose_spec hspec.2
      have hr_spec := Classical.choose_spec hd_spec
      exact Eq.subst (motive := fun y => ¬ Good y _ _) hm_eq hr_spec.2
    exact hPickSpec hnGood
  -- Now upgrade classHybridScaled on the strip to q₀ * classSmoothedCount using q₀ < p!
  have hq_lt_strip : ∀ᶠ x : ℕ in atTop, 2 * (Real.log (2 + (x : ℝ))) ^ 2 < (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := by
    have hlim : Tendsto (fun t : ℝ => (Real.log (2 + t)) ^ 2 * (Real.log t) ^ 4 / t) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => (Real.log (2 + t)) ^ 2 / t ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
        have hA := (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
          (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
        have hB : Tendsto (fun t : ℝ => ((2 + t) / t) ^ (1 / 2 : ℝ)) atTop (nhds 1) := by
          have hlin : Tendsto (fun t : ℝ => (2 + t) / t) atTop (nhds 1) := by
            have := (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
            rw [zero_add] at this
            refine this.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
            dsimp only [id_eq]
            field_simp [ht.ne']
          have hcomp := (Real.continuousAt_rpow_const 1 (1 / 2) (Or.inl one_ne_zero)).tendsto.comp hlin
          simpa only [Function.comp_def, Real.one_rpow] using hcomp
        have hAB := hA.mul hB
        rw [zero_mul] at hAB
        refine hAB.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
        dsimp only [Function.comp_apply, id_eq]
        rw [Real.rpow_natCast, Real.div_rpow (by linarith) ht.le]
        field_simp [(Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 + t) (1 / 2 : ℝ)).ne',
                    (Real.rpow_pos_of_pos ht (1 / 2 : ℝ)).ne']
      have h2 : Tendsto (fun t : ℝ => (Real.log t) ^ 4 / t ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
        simpa [Real.rpow_natCast] using
          (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      have h12 := h1.mul h2
      rw [mul_zero] at h12
      refine h12.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
      have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
        rw [← Real.rpow_add ht]; norm_num
      rw [div_mul_div_comm, hsq]
    have hc := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_gt_atTop (10 : ℕ), hc.eventually (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx10 hlt
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have h1 := (div_lt_iff₀ hx0).mp hlt
    rw [lt_div_iff₀ (pow_pos hlog_pos 4)]
    linarith
  filter_upwards [eventually_gt_atTop (10 : ℕ), hUnifGood, hq_lt_strip] with x hx10 hUG hqstrip
  intro d r_in hv
  obtain ⟨hS1, hS2⟩ := hUG d r_in hv
  refine ⟨?_, hS2⟩
  refine le_trans (le_of_eq ?_) hS1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  have hp_mem := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := hp_mem.2
  have hp_gt : (x : ℝ) / (Real.log (x : ℝ)) ^ 4 < (p : ℝ) :=
    (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hp_mem.1).1
  have hq_le : (classMod d : ℝ) ≤ 2 * (Real.log (2 + (x : ℝ))) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d) hv.2.1 2
    have hcast : (classMod d : ℝ) = 2 * (d : ℝ) ^ 2 := by unfold classMod; push_cast; ring
    linarith
  have hq_lt_p : classMod d < p := by
    have : (classMod d : ℝ) < (p : ℝ) := (hq_le.trans_lt hqstrip).trans hp_gt
    exact_mod_cast this
  have hq_pos : 0 < classMod d := by unfold classMod; nlinarith [hv.1]
  have hcop : p.Coprime (classMod d) :=
    hp_prime.coprime_iff_not_dvd.mpr fun hdvd => (Nat.le_of_dvd hq_pos hdvd).not_gt hq_lt_p
  unfold classHybridScaled
  rw [ite_eq_left (by exact_mod_cast (show 0 < x by omega) : (0 : ℝ) < (x : ℝ)),
      hybridClassCount, ite_eq_left hcop]

end Conjectures.QuadraticPrimes.RedAForcedFinal

open Conjectures.QuadraticPrimes.RedAForcedFinal in
theorem Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor :
    (∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ d r : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log (2 + (X : ℝ)) →
        r < d^2 → d^2 ∣ r^2 + 1 →
        ∃ n p : ℕ, X < n ∧ n ≤ 2 * X ∧ Odd n ∧ n % (d^2) = r ∧
          p.Prime ∧ p ∣ n^2 + 1 ∧ n^1323 < p^1000) := by
  have hpow_gap : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ^ (1323 : ℕ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop ((2 : ℝ) ^ (1323 : ℕ)))
  have hq_le_X : ∀ᶠ X : ℕ in atTop, 2 * (Real.log (2 + (X : ℝ))) ^ 2 ≤ (X : ℝ) := by
    have hlim : Tendsto (fun t : ℝ => (Real.log (2 + t)) ^ 2 / t) atTop (nhds 0) := by
      have hA := (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
      have hB : Tendsto (fun t : ℝ => (2 + t) / t) atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
        rw [zero_add] at this
        refine this.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
        dsimp only [id_eq]
        field_simp [ht.ne']
      have hAB := hA.mul hB
      rw [zero_mul] at hAB
      refine hAB.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
      dsimp only [Function.comp_apply, id_eq]
      rw [Real.rpow_natCast, Real.rpow_one]
      field_simp [(by linarith : (2 + t : ℝ) ≠ 0), ht.ne']
    filter_upwards [eventually_gt_atTop (10 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))]
      with X hX hlt
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have := (div_lt_iff₀ hX0).mp hlt
    linarith
  have hAll : ∀ᶠ X : ℕ in atTop,
      3 ≤ X ∧ (2 : ℝ) ^ (1323 : ℕ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) ∧
      2 * (Real.log (2 + (X : ℝ))) ^ 2 ≤ (X : ℝ) ∧
      (∀ d r : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log (2 + (X : ℝ)) → r < d ^ 2 → d ^ 2 ∣ r ^ 2 + 1 →
        ∃ n p : ℕ, X < n ∧ n ≤ 2 * X ∧ Odd n ∧ n % (d ^ 2) = r ∧
          p.Prime ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000) := by
    filter_upwards [eventually_ge_atTop (10 : ℕ), hpow_gap, hq_le_X,
      class_primeMass_lower_of_strip_upper, class_uniform_three_bands_and_strip]
      with X hX10 hGap hqX hCheb hSieve
    refine ⟨by omega, hGap, hqX, ?_⟩
    intro d r hd hdlog hr hroot
    let q₀ := classMod d
    let r₀ := classRoot d r
    let W (n : ℕ) : ℝ := if n % q₀ = r₀ then (q₀ : ℝ) * (fixedWindow ((n : ℝ) / (X : ℝ))).re else 0
    let M := fixedIntegral * (X : ℝ) * Real.log (X : ℝ)
    let c := (X : ℝ) ^ (132301 / 100000 : ℝ)
    have hXpos : 0 < X := by omega
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
    have hq0_pos : 0 < q₀ := classMod_pos hd
    have hr0_lt : r₀ < q₀ := classRoot_lt hr
    have hqroot : q₀ ∣ r₀ ^ 2 + 1 := classMod_dvd_classRoot_sq_add_one hroot
    have hq_le_X_nat : q₀ ≤ X := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d) hdlog 2
      have hcast : (q₀ : ℝ) = 2 * (d : ℝ) ^ 2 := by unfold q₀ classMod; push_cast; ring
      have : (q₀ : ℝ) ≤ (X : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨hStrip, hBand⟩ := hSieve d r ⟨hd, hdlog, hr, hroot⟩
    have hLower : (1 - 1 / 100000) * M ≤ primeMass X W (fun _ => True) := by
      simpa only [M, mul_assoc] using hCheb d r hd hdlog hr hroot (by simpa only [M, mul_assoc] using hStrip)
    have hUpper : primeMass X W (fun p => (p : ℝ) ≤ c) ≤ (1 - 1 / 20000) * M := by
      have hW_scale : primeMass X W (fun p => (p : ℝ) ≤ c) =
          (q₀ : ℝ) * primeMass X (fun n => if n % q₀ = r₀ then (fixedWindow ((n : ℝ) / (X : ℝ))).re else 0)
            (fun p => (p : ℝ) ≤ c) := by
        unfold primeMass W
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        by_cases h : n % q₀ = r₀
        · simp [h]; ring
        · simp [h]
      rw [hW_scale, classPrimeMass_eq_hybrid_sum hq0_pos hr0_lt hqroot hXpos hq_le_X_nat
            fixedWindow fixedWindow_support (fun p => (p : ℝ) ≤ c), Finset.mul_sum]
      refine le_trans (le_of_eq ?_) hBand
      apply Finset.sum_congr rfl; intro p _
      unfold classHybridScaled
      rw [ite_eq_left hX0]
      ring
    have hPart := primeMass_partition_boundary X W (fun _ => True) (fun p => (p : ℝ) ≤ c)
    have hTrueAnd : (fun p : ℕ => True ∧ (p : ℝ) ≤ c) = (fun p : ℕ => (p : ℝ) ≤ c) := by
      funext p; exact true_and _
    have hTrueNot : (fun p : ℕ => True ∧ ¬ (p : ℝ) ≤ c) = (fun p : ℕ => c < (p : ℝ)) := by
      funext p; exact propext (by simp [not_le])
    rw [hTrueAnd, hTrueNot] at hPart
    have hM_pos : 0 < M := by
      have hI : 0 < fixedIntegral := lt_of_lt_of_le (by norm_num) fixedIntegral_bounds.1
      have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      exact mul_pos (mul_pos hI hX0) hlog
    have hPosMass : 0 < primeMass X W (fun p => c < (p : ℝ)) := by
      linarith [hLower, hUpper, hPart, hM_pos]
    unfold primeMass at hPosMass
    obtain ⟨n, hnIoc, hnPos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPosMass.ne'
    have hWn_ne : W n ≠ 0 := fun h => hnPos (by rw [h, zero_mul])
    have hn_mod : n % q₀ = r₀ := by
      by_contra hne
      exact hWn_ne (by simp [W, hne])
    have ⟨hn_odd, hn_mod_sq⟩ := (odd_and_mod_iff_mod_classMod (odd_of_sq_dvd_sq_add_one hroot) hr (n := n)).mpr hn_mod
    have hSum_ne : (∑ p ∈ Finset.filter (fun p : ℕ => X < p ∧ c < (p : ℝ)) (n ^ 2 + 1).primeFactors,
        Real.log (p : ℝ)) ≠ 0 :=
      fun h => hnPos (by rw [h, mul_zero])
    obtain ⟨p, hp_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSum_ne
    obtain ⟨hp_pf, _, hpc⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.mp hnIoc
    refine ⟨n, p, hn_gt, hn_le, hn_odd, hn_mod_sq, hp_prime, hp_dvd, ?_⟩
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
  exact ⟨max X₀ 3, le_max_right _ _, fun X hX => (hX₀ X ((le_max_left _ _).trans hX)).2.2.2⟩
end

end
