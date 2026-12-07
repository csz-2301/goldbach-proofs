import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
Ported from plasma-ai/erdos-122 (Apache-2.0 License).
Contains the minimal closure proving `BadWidth (fun n => (Nat.totient n : ℝ))`,
followed by a direct bridge to `Conjectures.Erdos.P122`.
-/

section

/-!
# Statement of Erdős Problem 122: a density criterion for growing interval widths

The definitions here repeat those of `Challenge.lean` for the proof
development; Comparator requires them to agree exactly. `BadWidth`, an integer
width that keeps the normalized counts bounded, is a local addition used by the
proof.
-/


namespace Erdos122

/-- Natural density zero, measured on the initial segments `[0, n)`. -/
def DensityZero (S : Set ℕ) : Prop := by
  classical
  exact ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    k * ((Finset.range n).filter (fun u => u ∈ S)).card ≤ n

/-- Number of positive indices with shifted value in the open interval `(x, x+h)`.
For nonnegative `f`, every hit has index below the right endpoint. -/
noncomputable def hits (f : ℕ → ℝ) (x h : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌈x + h⌉₊).filter
    (fun n : ℕ => x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)).card

/-- A positive width grows to infinity at real starts. Its ratio to `f`
tends to zero at integer starts outside one set of density zero. -/
def Admissible (f : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 < F x) ∧
  (∀ L : ℕ, ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → (L : ℝ) ≤ F x) ∧
  ∃ S : Set ℕ, DensityZero S ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ u ≥ N, u ∉ S →
    (m : ℝ) * F u ≤ f u

/-- Every admissible width has arbitrarily large normalized counts on every tail. -/
def Clustering (f : ℕ → ℝ) : Prop :=
  ∀ F : ℝ → ℝ, Admissible f F → ∀ C N : ℕ, ∃ x : ℝ,
    (N : ℝ) ≤ x ∧ (C : ℝ) * F x < (hits f x (F x) : ℝ)

/-- Starts where every integer width between `L` and `f u / m` gives more
than `C` hits per unit of width. The criterion uses positive `m`. -/
def obstructions (f : ℕ → ℝ) (C L m : ℕ) : Set ℕ :=
  {u | ∀ w : ℕ, L ≤ w → (m : ℝ) * (w : ℝ) ≤ f u → C * w < hits f u w}

/-- For every count bound, some fixed minimum width and scale give an
obstruction set of positive upper natural density. -/
def Criterion (f : ℕ → ℝ) : Prop :=
  ∀ C : ℕ, 2 ≤ C → ∃ L m : ℕ, 1 ≤ L ∧ 1 ≤ m ∧
    ¬ DensityZero (obstructions f C L m)

/-- An integer width witnessing eventual boundedness of the normalized counts. -/
def BadWidth (f : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∃ w : ℕ → ℕ,
    (∀ L : ℕ, ∃ N : ℕ, ∀ u ≥ N, L ≤ w u) ∧
    (∃ S : Set ℕ, DensityZero S ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ u ≥ N, u ∉ S →
      (m : ℝ) * (w u : ℝ) ≤ f u) ∧
    (∃ N : ℕ, ∀ u ≥ N, hits f u (w u) ≤ C * w u)

end Erdos122

end

section

/-!
# Bounds for interval hit counts

Enlarging an interval preserves every hit, and the cutoff bounds the number of
positive indices that can contribute.
-/


namespace Erdos122

/-- For nonnegative shifts the finite cutoff includes every positive input
whose shifted value lies in the open interval. -/
theorem mem_hit_indices_iff {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (x h : ℝ) (n : ℕ) :
    n ∈ (Finset.Icc 1 ⌈x + h⌉₊).filter
      (fun i : ℕ => x < (i : ℝ) + f i ∧ (i : ℝ) + f i < x + h) ↔
      0 < n ∧ x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, _⟩, hx, hh⟩
    exact ⟨hn, hx, hh⟩
  · rintro ⟨hn, hx, hh⟩
    have hle : (n : ℝ) ≤ (⌈x + h⌉₊ : ℝ) :=
      ((le_add_of_nonneg_right (hf n hn)).trans_lt hh).le.trans (Nat.le_ceil _)
    exact ⟨⟨hn, by exact_mod_cast hle⟩, hx, hh⟩

/-- An integer start and width give at most as many hits as there are positive
indices up to their sum. -/
theorem hits_int_le (f : ℕ → ℝ) (u w : ℕ) : hits f u w ≤ u + w := by
  classical
  unfold hits
  apply le_trans (Finset.card_filter_le ..)
  rw [← Nat.cast_add, Nat.ceil_natCast, Nat.card_Icc]
  omega

/-- Every input counted in an interval is counted in a containing interval. -/
theorem hits_mono_interval {f : ℕ → ℝ} {x h y k : ℝ} (hleft : y ≤ x)
    (hright : x + h ≤ y + k) : hits f x h ≤ hits f y k := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn1, hnx, hnh⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hn1).1, (Finset.mem_Icc.mp hn1).2.trans (Nat.ceil_mono hright)⟩,
    lt_of_le_of_lt hleft hnx, lt_of_lt_of_le hnh hright⟩

end Erdos122

end

section

/-!
# A diagonal union of density-zero sets

Each set of an increasing sequence of density-zero sets is used only from a
start beyond which its counts are small. The stage at a start is the largest
index whose cutoff has passed, so the stages grow and the diagonal exceptional
set still has density zero.
-/


namespace Erdos122

/-- An increasing sequence of density-zero sets admits stages tending to infinity
whose diagonal exceptional set still has density zero. -/
theorem densityZero_diagonal (E : ℕ → Set ℕ) (hm : Monotone E)
    (hz : ∀ j, DensityZero (E j)) :
    ∃ s : ℕ → ℕ, (∀ L : ℕ, ∃ N : ℕ, ∀ u ≥ N, L ≤ s u) ∧
      DensityZero {u | u ∈ E (s u)} := by
  classical
  choose cutoff hcutoff using fun j => hz j j
  let stage (u : ℕ) := Nat.findGreatest (fun j => cutoff j ≤ u) u
  have hmono : Monotone stage := by
    intro u v huv
    exact Nat.findGreatest_mono (fun _ hj => le_trans hj huv) huv
  have hstage (k n : ℕ) (hn : max k (cutoff k) ≤ n) : k ≤ stage n :=
    Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  refine ⟨stage, fun k => ⟨max k (cutoff k), hstage k⟩, ?_⟩
  intro k
  refine ⟨max k (cutoff k), ?_⟩
  intro n hn
  have hbound : cutoff (stage n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => cutoff j ≤ n)
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  -- Every earlier exceptional point belongs to the stage used at n.
  have hsub : (Finset.range n).filter (fun u => u ∈ E (stage u)) ⊆
      (Finset.range n).filter (fun u => u ∈ E (stage n)) := by
    intro u hu
    obtain ⟨hur, hue⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hur, hm (hmono (Nat.le_of_lt (Finset.mem_range.mp hur))) hue⟩
  exact (Nat.mul_le_mul (hstage k n hn) (Finset.card_le_card hsub)).trans
    (hcutoff (stage n) n hbound)

end Erdos122

end

section

/-!
# Selecting one width from fixed-parameter bounds

Outside the diagonal exceptional set, a failed obstruction supplies a small
width with bounded hit count. On the exceptional set, taking the width at
least as large as the start bounds the hit count by twice the width.
-/


namespace Erdos122

/-- If every obstruction set for some bound has density zero, select one
growing integer width whose normalized counts stay bounded. -/
theorem badWidth_of_not_criterion {f : ℕ → ℝ} (h : ¬ Criterion f) : BadWidth f := by
  classical
  obtain ⟨C, hC⟩ := Classical.not_forall.mp h
  have htwo : 2 ≤ C := by
    by_contra hn
    exact hC fun hle => (hn hle).elim
  let E (j : ℕ) := obstructions f C (j + 1) (j + 1)
  have hzero (j : ℕ) : DensityZero (E j) := by
    by_contra hn
    exact hC fun _ => ⟨j + 1, j + 1, Nat.succ_pos _, Nat.succ_pos _, hn⟩
  have hmono : Monotone E := by
    intro i j hij u hu w hw hsmall
    have hle := Nat.succ_le_succ hij
    apply hu w (hle.trans hw)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg w)).trans hsmall
  obtain ⟨s, hs, hS⟩ := densityZero_diagonal E hmono hzero
  have widths (u : ℕ) : ∃ w : ℕ, s u + 1 ≤ w ∧
      (u ∉ E (s u) → ((s u + 1 : ℕ) : ℝ) * w ≤ f u) ∧ hits f u w ≤ C * w := by
    by_cases hu : u ∈ E (s u)
    · let w := max u (s u + 1)
      refine ⟨w, le_max_right _ _, fun hn => (hn hu).elim, ?_⟩
      calc
        hits f u w ≤ u + w := hits_int_le f u w
        _ ≤ w + w := Nat.add_le_add_right (le_max_left _ _) _
        _ = 2 * w := (two_mul _).symm
        _ ≤ C * w := Nat.mul_le_mul_right _ htwo
    · have hex : ∃ w : ℕ, s u + 1 ≤ w ∧
          ((s u + 1 : ℕ) : ℝ) * w ≤ f u ∧ hits f u w ≤ C * w := by
        by_contra hn
        apply hu
        intro w hw hsmall
        exact lt_of_not_ge fun hle => hn ⟨w, hw, hsmall, hle⟩
      obtain ⟨w, hw, hsmall, hcount⟩ := hex
      exact ⟨w, hw, fun _ => hsmall, hcount⟩
  choose w hw hsmall hcount using widths
  refine ⟨C, htwo, w, ?_, ⟨{u | u ∈ E (s u)}, hS, ?_⟩, ⟨0, fun u _ => hcount u⟩⟩
  · intro L
    obtain ⟨N, hN⟩ := hs L
    exact ⟨N, fun u hu => (hN u hu).trans ((Nat.le_succ _).trans (hw u))⟩
  · intro m
    obtain ⟨N, hN⟩ := hs m
    refine ⟨N, fun u hu hgood => ?_⟩
    have hle : m ≤ s u + 1 := (hN u hu).trans (Nat.le_succ _)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg (w u))).trans
      (hsmall u hgood)

end Erdos122

end

section

/-!
# Mean bounds for divisor sums

A divisor contributes only at its multiples. For reciprocal weights, their
frequencies turn the mean bound into a tail of the reciprocal-square sum.
-/


namespace Erdos122

open Finset

/-- Count multiples of each divisor before summing its nonnegative weight. -/
theorem sum_weighted_multiples_le (N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ D, if d ∣ n then w d else 0) ≤
      (N : ℝ) * ∑ d ∈ D, w d / (d : ℝ) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hinterval : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc, Nat.succ_le_iff]
  rw [hinterval, ← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  calc
    ((N / d : ℕ) : ℝ) * w d ≤ ((N : ℝ) / (d : ℝ)) * w d :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (hw d hd)
    _ = (N : ℝ) * (w d / (d : ℝ)) := by rw [div_mul_eq_mul_div, mul_div_assoc]

/-- The tail of a finite reciprocal-square sum is bounded by the reciprocal
of the cutoff. -/
theorem sum_inv_sq_tail_le (K N : ℕ) (hK : 0 < K) :
    (∑ d ∈ Ioc K N, (d : ℝ)⁻¹ ^ 2) ≤ (K : ℝ)⁻¹ := by
  by_cases h : K ≤ N
  · simp_rw [inv_pow]
    exact (sum_Ioc_inv_sq_le_sub hK.ne' h).trans
      (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N)))
  · rw [Ioc_eq_empty (by omega), sum_empty]
    exact inv_nonneg.mpr (Nat.cast_nonneg K)

end Erdos122

end

section

/-!
# Elementary hypotheses on normalized shifts

Periodic approximations control the mean error of the normalized values.
The small-ratio condition controls the proportion of values near zero.
-/


namespace Erdos122

/-- The normalized values of `f` have nonnegative periodic approximations
with arbitrarily small mean absolute error on positive initial segments. -/
def PeriodicApprox (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : ℕ) (g : ℕ → ℝ),
    0 < P ∧ Function.Periodic g P ∧ (∀ n, 0 ≤ g n) ∧
      ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, |f n / (n : ℝ) - g n| ≤ ε * (N : ℝ)

/-- The upper proportion of positive indices where the normalized value is
below a positive threshold can be made arbitrarily small. -/
def SmallRatioTail (f : ℕ → ℝ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (((Finset.Icc 1 N).filter (fun n => f n < δ * (n : ℝ))).card : ℝ) ≤ ε * (N : ℝ)

/-- Number of positive indices at most `N` whose shifted value is at most `N`. -/
noncomputable def cumulative (f : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) + f n ≤ (N : ℝ))).card

end Erdos122

end

section

/-!
# Periodic approximations to the totient ratio

Truncating Euler's product at small primes leaves a summable mean error.
The mean of the negative logarithm bounds the frequency of small ratios.
-/


open Finset

namespace Erdos122

private noncomputable def primeFactor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private theorem primeFactor_pos {p : ℕ} (hp : 2 ≤ p) : 0 < primeFactor p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')

private theorem primeFactor_le_one (p : ℕ) : primeFactor p ≤ 1 := by
  exact sub_le_self _ (by positivity)

private theorem totient_ratio_eq_prod {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, primeFactor p := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr (by simpa [primeFactor, mul_comm] using h)

private def smallPrimes (P : ℕ) : Finset ℕ := (range (P + 1)).filter Nat.Prime

private noncomputable def totientTrunc (P n : ℕ) : ℝ :=
  ∏ p ∈ (smallPrimes P).filter (fun p => p ∣ n), primeFactor p

private theorem totientTrunc_pos (P n : ℕ) : 0 < totientTrunc P n := by
  apply prod_pos
  intro p hp
  exact primeFactor_pos (mem_filter.mp (mem_filter.mp hp).1).2.two_le

private theorem totientTrunc_periodic (P : ℕ) :
    Function.Periodic (totientTrunc P) (∏ p ∈ smallPrimes P, p) := by
  intro n
  unfold totientTrunc
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, (Nat.dvd_add_iff_left (dvd_prod_of_mem id hp)).mpr hdvd⟩
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, (Nat.dvd_add_iff_left (dvd_prod_of_mem id hp)).mp hdvd⟩

private theorem one_sub_primeProduct_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    1 - (∏ p ∈ S, primeFactor p) ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : primeFactor a ≤ 1 := primeFactor_le_one a
    have hS' : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (mem_insert_of_mem hp)
    have hprod : ∏ p ∈ S, primeFactor p ≤ 1 :=
      prod_le_one₀ (fun p hp => (primeFactor_pos (hS' p hp)).le)
        (fun p _ => primeFactor_le_one p)
    rw [prod_insert ha, sum_insert ha]
    calc
      _ = (a : ℝ)⁻¹ + primeFactor a * (1 - ∏ p ∈ S, primeFactor p) := by
        unfold primeFactor
        ring
      _ ≤ _ := add_le_add_right
        ((mul_le_of_le_one_left (sub_nonneg.mpr hprod) h1).trans (ih hS')) _

private theorem totientTrunc_error (P : ℕ) {n : ℕ} (hn : 0 < n) :
    |(n.totient : ℝ) / n - totientTrunc P n| ≤
      ∑ p ∈ n.primeFactors.filter (fun p => P < p), (p : ℝ)⁻¹ := by
  have htrunc : (smallPrimes P).filter (fun p => p ∣ n) =
      n.primeFactors.filter (fun p => p ≤ P) := by
    ext p
    simp [smallPrimes, Nat.mem_primeFactors, hn.ne']
    tauto
  let S := n.primeFactors.filter (fun p => p ≤ P)
  let T := n.primeFactors.filter (fun p => P < p)
  have hpS : ∀ p ∈ S, 2 ≤ p :=
    fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hpT : ∀ p ∈ T, 2 ≤ p :=
    fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hsplit : (∏ p ∈ S, primeFactor p) * (∏ p ∈ T, primeFactor p) =
      ∏ p ∈ n.primeFactors, primeFactor p := by
    simpa [S, T, not_le] using
      prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ P) primeFactor
  have hS0 : 0 ≤ ∏ p ∈ S, primeFactor p :=
    prod_nonneg (fun p hp => (primeFactor_pos (hpS p hp)).le)
  have hS1 : ∏ p ∈ S, primeFactor p ≤ 1 :=
    prod_le_one₀ (fun p hp => (primeFactor_pos (hpS p hp)).le) (fun p _ => primeFactor_le_one p)
  have hT1 : ∏ p ∈ T, primeFactor p ≤ 1 :=
    prod_le_one₀ (fun p hp => (primeFactor_pos (hpT p hp)).le) (fun p _ => primeFactor_le_one p)
  rw [totient_ratio_eq_prod hn, totientTrunc, htrunc, ← hsplit]
  change |(∏ p ∈ S, primeFactor p) * (∏ p ∈ T, primeFactor p) -
    (∏ p ∈ S, primeFactor p)| ≤ ∑ p ∈ T, (p : ℝ)⁻¹
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hS0 hT1)), neg_sub, ← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hT1) hS1).trans (one_sub_primeProduct_le T hpT)

private theorem neg_log_primeFactor_le {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (primeFactor p) ≤ 2 * (p : ℝ)⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  calc
    -Real.log (primeFactor p) ≤ (primeFactor p)⁻¹ - 1 := by
      linarith [Real.one_sub_inv_le_log_of_pos (primeFactor_pos hp)]
    _ = 1 / ((p : ℝ) - 1) := by
      simp only [primeFactor, ← one_div]
      rw [show 1 - (1 : ℝ) / p = ((p : ℝ) - 1) / p by field_simp,
        one_div_div]
      field_simp
      ring
    _ ≤ 2 * (p : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hp1 hp0).mpr
      linarith

private theorem neg_log_totient_ratio_le {n : ℕ} (hn : 0 < n) :
    -Real.log ((n.totient : ℝ) / n) ≤ 2 * ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  rw [totient_ratio_eq_prod hn, Real.log_prod
    (fun _ hp => (primeFactor_pos (Nat.prime_of_mem_primeFactors hp).two_le).ne'),
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact sum_le_sum fun _ hp => neg_log_primeFactor_le (Nat.prime_of_mem_primeFactors hp).two_le

private theorem sum_tail_primeFactors_le (K N : ℕ) (hK : 0 < K) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors.filter (fun p => K < p), (p : ℝ)⁻¹) ≤
      (N : ℝ) * (K : ℝ)⁻¹ := by
  classical
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ Ioc K N, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpn, hpK⟩ := mem_filter.mp hp
        exact mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨hpK, (Nat.le_of_mem_primeFactors hpn).trans (mem_Icc.mp hn).2⟩,
            Nat.dvd_of_mem_primeFactors hpn⟩
      · intro p _ _
        positivity
    _ ≤ (N : ℝ) * ∑ p ∈ Ioc K N, (p : ℝ)⁻¹ / (p : ℝ) :=
      sum_weighted_multiples_le N (Ioc K N) _ (by intro p hp; positivity)
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv, ← pow_two]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K N hK) (Nat.cast_nonneg N)

/-- Euler products over finitely many small primes approximate the totient ratio in mean. -/
theorem totient_periodicApprox : PeriodicApprox (fun n => (n.totient : ℝ)) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
  have hKpos : (0 : ℝ) < K := (inv_pos.mpr hε).trans hK
  have hKnat : 0 < K := by exact_mod_cast hKpos
  have hKinv : (K : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hKpos hε).2 hK.le
  refine ⟨∏ p ∈ smallPrimes K, p, totientTrunc K, ?_, totientTrunc_periodic K,
    fun n => (totientTrunc_pos K n).le, fun N => ?_⟩
  · exact prod_pos fun _ hp => (mem_filter.mp hp).2.pos
  · calc
      _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors.filter (fun p => K < p), (p : ℝ)⁻¹ :=
        sum_le_sum fun _ hn => totientTrunc_error K (mem_Icc.mp hn).1
      _ ≤ (N : ℝ) * (K : ℝ)⁻¹ := sum_tail_primeFactors_le K N hKnat
      _ = (K : ℝ)⁻¹ * (N : ℝ) := mul_comm ..
      _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_right hKinv (Nat.cast_nonneg N)

private theorem sum_neg_log_totient_ratio_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, -Real.log ((n.totient : ℝ) / n)) ≤ 2 * (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, 2 * ∑ p ∈ n.primeFactors.filter (fun p => 1 < p), (p : ℝ)⁻¹ := by
      refine sum_le_sum fun n hn => ?_
      rw [filter_true_of_mem (fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt)]
      exact neg_log_totient_ratio_le (mem_Icc.mp hn).1
    _ = 2 * ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors.filter (fun p => 1 < p), (p : ℝ)⁻¹ :=
      (mul_sum ..).symm
    _ ≤ _ := by
      have h := sum_tail_primeFactors_le 1 N Nat.one_pos
      simpa using mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)

/-- The proportion of small totient ratios tends uniformly to zero with the threshold. -/
theorem totient_smallRatioTail : SmallRatioTail (fun n => (n.totient : ℝ)) := by
  classical
  intro ε hε
  let M : ℝ := 2 / ε
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := Real.exp (-M)
  refine ⟨δ, Real.exp_pos _, 0, fun N _ => ?_⟩
  let B := (Icc 1 N).filter (fun (n : ℕ) => (n.totient : ℝ) < δ * (n : ℝ))
  change (B.card : ℝ) ≤ ε * (N : ℝ)
  have hcount : M * (B.card : ℝ) ≤ 2 * (N : ℝ) := calc
    _ = ∑ _n ∈ B, M := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ B, -Real.log ((n.totient : ℝ) / n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hnN, hnδ⟩ := mem_filter.mp hn
      have hnpos : 0 < n := (mem_Icc.mp hnN).1
      have hncast : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      have hφpos : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hnpos)
      have hlog := Real.log_lt_log (div_pos hφpos hncast) ((div_lt_iff₀ hncast).mpr hnδ)
      rw [show δ = Real.exp (-M) from rfl, Real.log_exp] at hlog
      linarith
    _ ≤ ∑ n ∈ Icc 1 N, -Real.log ((n.totient : ℝ) / n) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro n hn _
      apply neg_nonneg.mpr
      refine Real.log_nonpos (by positivity) ?_
      have hncast : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      exact (div_le_one hncast).mpr (Nat.cast_le.mpr (Nat.totient_le n))
    _ ≤ _ := sum_neg_log_totient_ratio_le N
  have hcancel : M * (ε * (N : ℝ)) = 2 * (N : ℝ) := by
    dsimp [M]
    field_simp
  exact le_of_mul_le_mul_left (hcount.trans_eq hcancel.symm) hM

end Erdos122

end

section

/-!
# Shifted counts for periodic approximations

For a nonnegative periodic ratio, each residue class contributes up to a
separate linear cutoff. The mean error bounds the number of indices where
the original ratio differs significantly from its approximation. All other
indices are handled by slightly moving the cutoff.
-/


open Filter
open scoped BigOperators Topology

namespace Erdos122

private noncomputable def ratioIndices (g : ℕ → ℝ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) * (1 + g n) ≤ x)

private theorem mem_ratioIndices {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {x : ℝ} {n : ℕ} :
    n ∈ ratioIndices g x ↔ 0 < n ∧ (n : ℝ) * (1 + g n) ≤ x := by
  classical
  rw [ratioIndices, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun ⟨⟨hn, _⟩, h⟩ => ⟨hn, h⟩
  · rintro ⟨hn, h⟩
    have hn' : (n : ℝ) ≤ x :=
      (le_mul_of_one_le_right (by positivity) (by linarith [hg n])).trans h
    exact ⟨⟨hn, Nat.le_floor hn'⟩, h⟩

private theorem residue_count_error {P r K : ℕ} (hP : 0 < P) (hr : r < P) :
    |(((Finset.Icc 1 K).filter (fun n => n % P = r)).card : ℝ) -
      (K : ℝ) / P| ≤ 2 := by
  classical
  let s := (Finset.Icc 1 K).filter (fun n => n % P = r)
  let t := (Finset.range K).filter (fun n => n % P = r)
  have hst : s ⊆ insert K t := by
    intro n hn
    obtain ⟨hn, hmod⟩ := Finset.mem_filter.mp hn
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hn).2 with hlt | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmod⟩)
    · simp [heq]
  have hts : t ⊆ insert 0 s := by
    intro n hn
    obtain ⟨hn, hmod⟩ := Finset.mem_filter.mp hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, (Finset.mem_range.mp hn).le⟩, hmod⟩)
  have hst' : (s.card : ℝ) ≤ t.card + 1 := by
    exact_mod_cast (Finset.card_le_card hst).trans (Finset.card_insert_le ..)
  have hts' : (t.card : ℝ) ≤ s.card + 1 := by
    exact_mod_cast (Finset.card_le_card hts).trans (Finset.card_insert_le ..)
  have ht : t.card = K / P + if r < K % P then 1 else 0 := by
    simpa [t, Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.count_eq_card_filter_range] using
      (Nat.count_modEq_card (b := K) hP r)
  have hlo : ((K / P : ℕ) : ℝ) ≤ (t.card : ℝ) := by
    exact_mod_cast (show K / P ≤ t.card by rw [ht]; omega)
  have hhi : (t.card : ℝ) ≤ ((K / P : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show t.card ≤ K / P + 1 by rw [ht]; split_ifs <;> omega)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hK : (P : ℝ) * ((K / P : ℕ) : ℝ) + ((K % P : ℕ) : ℝ) = K := by
    exact_mod_cast Nat.div_add_mod K P
  have hmod : ((K % P : ℕ) : ℝ) < P := by exact_mod_cast Nat.mod_lt K hP
  have hdivlo : ((K / P : ℕ) : ℝ) ≤ (K : ℝ) / P :=
    (le_div_iff₀ hP').2 (by nlinarith [show (0 : ℝ) ≤ ((K % P : ℕ) : ℝ) by positivity])
  have hdivhi : (K : ℝ) / P ≤ ((K / P : ℕ) : ℝ) + 1 :=
    (div_le_iff₀ hP').2 (by nlinarith)
  change |(s.card : ℝ) - (K : ℝ) / P| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem real_residue_count_error {P r : ℕ} (hP : 0 < P) (hr : r < P)
    {y : ℝ} (hy : 0 ≤ y) :
    |(((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % P = r)).card : ℝ) -
      y / P| ≤ 3 := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hfloor : |(⌊y⌋₊ : ℝ) / P - y / P| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ P from Nat.cast_nonneg P)]
    calc
      |(⌊y⌋₊ : ℝ) - y| / P ≤ 1 / P :=
        div_le_div_of_nonneg_right (Nat.abs_floor_sub_le hy) (by positivity)
      _ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hP')
  calc
    _ ≤ |(((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % P = r)).card : ℝ) -
          (⌊y⌋₊ : ℝ) / P| + |(⌊y⌋₊ : ℝ) / P - y / P| := abs_sub_le ..
    _ ≤ 3 := by linarith [residue_count_error (K := ⌊y⌋₊) hP hr]

private theorem periodic_count_error {P : ℕ} {g : ℕ → ℝ} (hP : 0 < P)
    (hp : Function.Periodic g P) (hg : ∀ n, 0 ≤ g n) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
      ∀ x : ℝ, 0 ≤ x → |((ratioIndices g x).card : ℝ) - x * κ| ≤ 3 * (P : ℝ) := by
  classical
  let κ := (∑ r ∈ Finset.range P, 1 / (1 + g r)) / (P : ℝ)
  have hκ₀ : 0 ≤ κ := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun r _ => div_nonneg zero_le_one (add_nonneg zero_le_one (hg r))
  have hκ₁ : κ ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hP)).2
    simpa using (Finset.sum_le_sum fun r (_ : r ∈ Finset.range P) =>
      (div_le_iff₀ (by linarith [hg r] : 0 < 1 + g r)).2 (by linarith [hg r]) :
        (∑ r ∈ Finset.range P, 1 / (1 + g r)) ≤ ∑ _r ∈ Finset.range P, (1 : ℝ))
  refine ⟨κ, hκ₀, hκ₁, fun x hx => ?_⟩
  let fiber (r : ℕ) := (Finset.Icc 1 ⌊x / (1 + g r)⌋₊).filter (fun n => n % P = r)
  have hcount : (ratioIndices g x).card = ∑ r ∈ Finset.range P, (fiber r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n : ℕ => n % P)
      (t := Finset.range P) (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hP))]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    ext n
    simp only [fiber, Finset.mem_filter, mem_ratioIndices hg, Finset.mem_Icc]
    by_cases heq : n % P = r
    · have hng : g n = g r := by rw [← hp.map_mod_nat n, heq]
      have hg' : 0 < 1 + g r := by linarith [hg r]
      simp [heq, hng, Nat.le_floor_iff (div_nonneg hx hg'.le), le_div_iff₀ hg',
        Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    · simp [heq]
  have hlinear : x * κ = ∑ r ∈ Finset.range P, (x / (1 + g r)) / (P : ℝ) := by
    simp only [κ, div_eq_mul_inv, one_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [hcount, Nat.cast_sum, hlinear, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Finset.range P,
        |((fiber r).card : ℝ) - (x / (1 + g r)) / (P : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range P, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact real_residue_count_error hP (Finset.mem_range.mp hr)
        (div_nonneg hx (add_nonneg zero_le_one (hg r)))
    _ = 3 * (P : ℝ) := by simp [mul_comm]

private theorem cast_card_le_add {s t u : Finset ℕ} (h : s ⊆ t ∪ u) :
    (s.card : ℝ) ≤ (t.card : ℝ) + (u.card : ℝ) := by
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le t u)

private theorem count_comparison {f g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hmean : ∑ n ∈ Finset.Icc 1 N, |f n / (n : ℝ) - g n| ≤ (δ * δ) * (N : ℝ)) :
    ((ratioIndices g ((1 - δ) * (N : ℝ))).card : ℝ) ≤
      (cumulative f N : ℝ) + δ * (N : ℝ) ∧
    (cumulative f N : ℝ) ≤
      ((ratioIndices g ((1 + δ) * (N : ℝ))).card : ℝ) + δ * (N : ℝ) := by
  classical
  let initial := Finset.Icc 1 N
  let counted := initial.filter (fun n : ℕ => (n : ℝ) + f n ≤ (N : ℝ))
  let error := fun n : ℕ => |f n / (n : ℝ) - g n|
  let bad := initial.filter (fun n => δ < error n)
  have hbad : (bad.card : ℝ) ≤ δ * (N : ℝ) := by
    apply (mul_le_mul_iff_right₀ hδ).1
    calc
      δ * (bad.card : ℝ) = ∑ _n ∈ bad, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ bad, error n := Finset.sum_le_sum fun _ hn => (Finset.mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ initial, error n := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ δ * (δ * (N : ℝ)) := by simpa only [mul_assoc] using hmean
  have hgood (n : ℕ) (hn : n ∈ initial) (hnb : n ∉ bad) :
      |(n : ℝ) + f n - (n : ℝ) * (1 + g n)| ≤ δ * (N : ℝ) := by
    have he : error n ≤ δ := le_of_not_gt fun he => hnb (Finset.mem_filter.mpr ⟨hn, he⟩)
    have hmem := Finset.mem_Icc.mp hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hmem.1)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hmem.2
    have heq : (n : ℝ) + f n - (n : ℝ) * (1 + g n) =
        (n : ℝ) * (f n / (n : ℝ) - g n) := by
      rw [mul_sub, mul_div_cancel₀ _ hpos.ne']
      ring
    rw [heq, abs_mul, abs_of_pos hpos]
    change (n : ℝ) * error n ≤ δ * (N : ℝ)
    exact (mul_le_mul_of_nonneg_left he hpos.le).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hnN hδ.le)
  have hlower : ratioIndices g ((1 - δ) * (N : ℝ)) ⊆ counted ∪ bad := by
    intro n hn
    obtain ⟨hn0, hshift⟩ := (mem_ratioIndices hg).1 hn
    have hnN : (n : ℝ) ≤ N := calc
      (n : ℝ) ≤ (n : ℝ) * (1 + g n) :=
        le_mul_of_one_le_right (by positivity) (by linarith [hg n])
      _ ≤ (1 - δ) * (N : ℝ) := hshift
      _ ≤ N := by nlinarith [show (0 : ℝ) ≤ N by positivity]
    have hnpre : n ∈ initial := Finset.mem_Icc.mpr ⟨hn0, by exact_mod_cast hnN⟩
    by_cases hnb : n ∈ bad
    · exact Finset.mem_union.mpr (Or.inr hnb)
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnpre, ?_⟩))
      have he := le_trans (le_abs_self _) (hgood n hnpre hnb)
      linarith
  have hupper : counted ⊆ ratioIndices g ((1 + δ) * (N : ℝ)) ∪ bad := by
    intro n hn
    obtain ⟨hnpre, hshift⟩ := Finset.mem_filter.mp hn
    by_cases hnb : n ∈ bad
    · exact Finset.mem_union.mpr (Or.inr hnb)
    · refine Finset.mem_union.mpr (Or.inl ((mem_ratioIndices hg).2
        ⟨(Finset.mem_Icc.mp hnpre).1, ?_⟩))
      have he := (abs_le.mp (hgood n hnpre hnb)).1
      linarith
  constructor
  · exact (cast_card_le_add hlower).trans (add_le_add_right hbad _)
  · exact (cast_card_le_add hupper).trans (add_le_add_right hbad _)

private theorem normalized_count_error {f g : ℕ → ℝ} {P : ℕ}
    (hP : 0 < P) (hp : Function.Periodic g P) (hg : ∀ n, 0 ≤ g n) :
    ∃ κ : ℝ, ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ n ∈ Finset.Icc 1 N, |f n / (n : ℝ) - g n| ≤ (δ * δ) * (N : ℝ)) →
      |(cumulative f N : ℝ) / (N : ℝ) - κ| ≤ 2 * δ + 3 * (P : ℝ) / N := by
  obtain ⟨κ, hκ₀, hκ₁, hcount⟩ := periodic_count_error hP hp hg
  refine ⟨κ, fun N hN δ hδ hδ₁ hmean => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo := (abs_le.mp (hcount ((1 - δ) * (N : ℝ))
    (mul_nonneg (sub_nonneg.mpr hδ₁) hN'.le))).1
  have hhi := (abs_le.mp (hcount ((1 + δ) * (N : ℝ)) (by positivity))).2
  obtain ⟨hcompareLo, hcompareHi⟩ := count_comparison hg N hδ hmean
  have hκerr : δ * (N : ℝ) * κ ≤ δ * (N : ℝ) :=
    mul_le_of_le_one_right (by positivity) hκ₁
  have herror : |(cumulative f N : ℝ) - (N : ℝ) * κ| ≤
      2 * δ * (N : ℝ) + 3 * (P : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← (mul_div_cancel_left₀ κ hN'.ne'), ← sub_div, abs_div, abs_of_pos hN']
  apply (div_le_iff₀ hN').2
  rwa [add_mul, div_mul_cancel₀ _ hN'.ne']

/-- Nonnegative shifts with small mean error from periodic normalized values
have an asymptotically linear cumulative count, with slope at most one. -/
theorem cumulative_converges {f : ℕ → ℝ} (_hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (ha : PeriodicApprox f) :
    ∃ κ : ℝ, κ ≤ 1 ∧ Tendsto
      (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) atTop (𝓝 κ) := by
  classical
  have hc : CauchySeq (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ : ℝ := min (ε / 8) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    obtain ⟨P, g, hP, hp, hg, hmean⟩ := ha (δ * δ) (mul_pos hδ hδ)
    obtain ⟨κ, herr⟩ := normalized_count_error hP hp hg (f := f)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * (P : ℝ) / δ)
    have htail (N : ℕ) (hN : max 1 N₀ ≤ N) :
        |(cumulative f N : ℝ) / (N : ℝ) - κ| ≤ 3 * δ := by
      have hNpos : 0 < N := (le_max_left 1 N₀).trans hN
      have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hN0' : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_right 1 N₀).trans hN
      have hN' : 3 * (P : ℝ) / δ < N := hN₀.trans_le hN0'
      have hterm : 3 * (P : ℝ) / N ≤ δ := (div_le_iff₀ hNpos').2
        (by simpa [mul_comm] using ((div_lt_iff₀ hδ).1 hN').le)
      exact (herr N hNpos δ hδ hδ₁ (hmean N)).trans (by linarith)
    refine ⟨max 1 N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    apply (abs_sub_le _ κ _).trans_lt
    rw [abs_sub_comm κ]
    have hδε : δ ≤ ε / 8 := min_le_left _ _
    linarith [htail m hm, htail n hn]
  obtain ⟨κ, hκ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨κ, le_of_tendsto' hκ ?_, hκ⟩
  intro N
  have hcard : cumulative f N ≤ N := by
    unfold cumulative
    apply (Finset.card_filter_le ..).trans
    simp [Nat.card_Icc]
  exact (div_le_div_of_nonneg_right
    (by exact_mod_cast hcard : (cumulative f N : ℝ) ≤ N) (Nat.cast_nonneg N)).trans
      (div_self_le_one _)

end Erdos122

end

section

/-!
# Non-clustering from linear cumulative counts

An asymptotically linear cumulative count bounds the hits at widths of any
fixed positive fraction of the start. The fraction can be chosen small enough
to defeat each fixed-parameter obstruction away from a small-ratio set.
-/


namespace Erdos122

open Filter Finset
open scoped Topology

/-- All hits in an open integer window occur in the corresponding difference
of closed cumulative counts. -/
private theorem hits_add_cumulative_le (f : ℕ → ℝ) (u w : ℕ) :
    hits f u w + cumulative f u ≤ cumulative f (u + w) := by
  classical
  let A (v : ℕ) := (Icc 1 v).filter (fun n : ℕ => (n : ℝ) + f n ≤ (v : ℝ))
  have hsub : A u ⊆ A (u + w) := by
    intro n hn
    obtain ⟨hn, hv⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hnu⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn₁, by omega⟩,
      hv.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) w])⟩
  have hcard : hits f u w ≤ (A (u + w) \ A u).card := by
    unfold hits
    rw [← Nat.cast_add, Nat.ceil_natCast]
    apply card_le_card
    intro n hn
    obtain ⟨hn, hleft, hright⟩ := mem_filter.mp hn
    exact mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hn, hright.le⟩, fun hn₀ => (not_le_of_gt hleft) (mem_filter.mp hn₀).2⟩
  change hits f u w + (A u).card ≤ (A (u + w)).card
  rw [← card_sdiff_add_card_eq_card hsub]
  exact Nat.add_le_add_right hcard _

private theorem eventually_good_width {f : ℕ → ℝ} {κ : ℝ} (hκ : κ ≤ 1)
    (hcount : Tendsto (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) atTop (𝓝 κ))
    (L m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : ℕ, ∀ u ≥ U, ∃ w : ℕ, L ≤ w ∧
      (m : ℝ) * (w : ℝ) ≤ δ * (u : ℝ) ∧ hits f u w ≤ 2 * w := by
  let a := min 1 (δ / (2 * ((m : ℝ) + 1)))
  have ha : 0 < a := lt_min zero_lt_one (div_pos hδ (by positivity))
  have ha₁ : a ≤ 1 := min_le_left ..
  have ham : 2 * (m : ℝ) * a ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 2 * ((m : ℝ) + 1) by positivity)).mp
      (min_le_right 1 (δ / (2 * ((m : ℝ) + 1))))
    nlinarith only [h, ha]
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp hcount) (a / 4) (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_ge (((L : ℝ) + 1) / a)
  refine ⟨max 1 (max B D), fun u hu => ?_⟩
  have hu₁ : 1 ≤ u := (le_max_left ..).trans hu
  have huB : B ≤ u := (le_max_left ..).trans ((le_max_right ..).trans hu)
  have huD : D ≤ u := (le_max_right ..).trans ((le_max_right ..).trans hu)
  have hlarge : (L : ℝ) + 1 ≤ a * (u : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (hD.trans (by exact_mod_cast huD))
  let w := ⌈a * (u : ℝ)⌉₊
  have hwlow : a * (u : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
  have hwupper : (w : ℝ) ≤ 2 * (a * (u : ℝ)) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ a * (u : ℝ) by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨w, by exact_mod_cast (show (L : ℝ) ≤ (w : ℝ) by linarith), ?_, ?_⟩
  · calc
      (m : ℝ) * (w : ℝ) ≤ (m : ℝ) * (2 * (a * (u : ℝ))) :=
        mul_le_mul_of_nonneg_left hwupper (Nat.cast_nonneg m)
      _ = (2 * (m : ℝ) * a) * (u : ℝ) := by ring
      _ ≤ δ * (u : ℝ) := mul_le_mul_of_nonneg_right ham (Nat.cast_nonneg u)
  have herror (v : ℕ) (hv₁ : 1 ≤ v) (hvB : B ≤ v) :
      |(cumulative f v : ℝ) - κ * (v : ℝ)| ≤ (a / 4) * (v : ℝ) := by
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
    have he := (hB v hvB).le
    rw [Real.dist_eq, div_sub' hv.ne', abs_div, abs_of_pos hv] at he
    simpa only [mul_comm (v : ℝ) κ] using (div_le_iff₀ hv).mp he
  have hlo := (abs_le.mp (herror u hu₁ huB)).1
  have hhi := (abs_le.mp (herror (u + w) (by omega) (by omega))).2
  have hh : (hits f u w : ℝ) + (cumulative f u : ℝ) ≤ (cumulative f (u + w) : ℝ) := by
    exact_mod_cast hits_add_cumulative_le f u w
  have hw₀ : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
  push_cast at hhi
  have hc : (hits f u w : ℝ) ≤ 2 * (w : ℝ) := by
    nlinarith only [hh, hlo, hhi, hwlow,
      mul_le_mul_of_nonneg_right hκ hw₀, mul_le_mul_of_nonneg_right ha₁ hw₀, hw₀]
  exact_mod_cast hc

private theorem densityZero_of_smallRatioTail {f : ℕ → ℝ} (htail : SmallRatioTail f)
    {S : Set ℕ} (hsub : ∀ δ : ℝ, 0 < δ → ∃ U : ℕ, ∀ u ≥ U,
      u ∈ S → f u < δ * (u : ℝ)) : DensityZero S := by
  classical
  intro k
  rcases k.eq_zero_or_pos with rfl | hk
  · exact ⟨0, by simp⟩
  let ε := (2 * (k : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, N₀, hN₀⟩ := htail ε hε
  obtain ⟨U, hU⟩ := hsub δ hδ
  let M := max 1 U
  refine ⟨max N₀ (2 * k * M), fun N hN => ?_⟩
  have hcover : (range N).filter (fun u => u ∈ S) ⊆
      range M ∪ (Icc 1 N).filter (fun n => f n < δ * (n : ℝ)) := by
    intro u hu
    obtain ⟨hur, huS⟩ := mem_filter.mp hu
    by_cases h : u < M
    · exact mem_union_left _ (mem_range.mpr h)
    · have hm := le_of_not_gt h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(le_max_left ..).trans hm, (mem_range.mp hur).le⟩,
        hU u ((le_max_right ..).trans hm) huS⟩)
  have hcard := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_range] at hcard
  have htail' := hN₀ N ((le_max_left ..).trans hN)
  have hprefix : (2 : ℝ) * (k : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 2 * k * M ≤ N from (le_max_right ..).trans hN)
  have hkε : (k : ℝ) * ε = 1 / 2 := by
    dsimp [ε]
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hreal : (((range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (M : ℝ) + ε * (N : ℝ) := by
    have hc : (((range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (M : ℝ) +
        (((Icc 1 N).filter (fun n => f n < δ * (n : ℝ))).card : ℝ) := by
      exact_mod_cast hcard
    exact hc.trans (add_le_add_right htail' _)
  have hscaled := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_add, ← mul_assoc, hkε] at hscaled
  have : (k : ℝ) * (((range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (N : ℝ) := by
    linarith only [hscaled, hprefix]
  exact_mod_cast this

/-- Linear cumulative counts and a vanishing upper proportion of small
normalized shifts imply non-clustering in the growing-width formulation. -/
theorem badWidth_of_cumulative_limit {f : ℕ → ℝ} {κ : ℝ} (hκ : κ ≤ 1)
    (hcount : Tendsto (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) atTop (𝓝 κ))
    (htail : SmallRatioTail f) : BadWidth f := by
  apply badWidth_of_not_criterion
  intro hc
  obtain ⟨L, m, _, _, hobs⟩ := hc 2 le_rfl
  apply hobs (densityZero_of_smallRatioTail htail ?_)
  intro δ hδ
  obtain ⟨U, hU⟩ := eventually_good_width hκ hcount L m hδ
  refine ⟨U, fun u hu huobs => ?_⟩
  obtain ⟨w, hwL, hwsmall, hw⟩ := hU u hu
  exact lt_of_not_ge (fun h => (not_lt_of_ge hw) (huobs w hwL (hwsmall.trans h)))

end Erdos122

end

section

private theorem erdos122_totient_badWidth :
    Erdos122.BadWidth (fun n : ℕ => (Nat.totient n : ℝ)) := by
  obtain ⟨κ, hκ, hcount⟩ := Erdos122.cumulative_converges
    (fun n _ => Nat.cast_nonneg (Nat.totient n)) Erdos122.totient_periodicApprox
  exact Erdos122.badWidth_of_cumulative_limit hκ hcount Erdos122.totient_smallRatioTail

theorem Conjectures.Erdos.P122 : ((
letI := Classical.propDecidable;
let HasProp (f : ℕ → ℕ) : Prop :=
  ∀ F : ℕ → ℕ, (∀ n : ℕ, 1 ≤ F n) → Filter.Tendsto F Filter.atTop Filter.atTop →
    (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun N : ℕ =>
        (Set.ncard {n : ℕ | n ≤ N ∧ ε < (F n : ℝ) / (f n : ℝ)} : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)) →
    (∀ M : ℝ, ∃ᶠ x : ℕ in Filter.atTop,
      M ≤ (Set.ncard {n : ℕ | (x : ℝ) < (n : ℝ) + (f n : ℝ) ∧
        (n : ℝ) + (f n : ℝ) < (x : ℝ) + (F x : ℝ)} : ℝ) / (F x : ℝ));
¬ HasProp Nat.totient
)) := by
  classical
  dsimp only
  intro hProp
  obtain ⟨C, _, w, hw_top, ⟨S, hS_zero, hS_small⟩, ⟨N_hit, hN_hit⟩⟩ := erdos122_totient_badWidth
  let F : ℕ → ℕ := fun u => max 1 (w u)
  have hF1 : ∀ n : ℕ, 1 ≤ F n := fun n => le_max_left 1 (w n)
  obtain ⟨N_one, hN_one⟩ := hw_top 1
  have hF_eq : ∀ u ≥ N_one, F u = w u := fun u hu => max_eq_right (hN_one u hu)
  have hF_top : Filter.Tendsto F Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro L
    obtain ⟨N, hN⟩ := hw_top L
    exact ⟨N, fun u hu => (hN u hu).trans (le_max_right 1 (w u))⟩
  have hF_dens : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun N : ℕ =>
        (Set.ncard {n : ℕ | n ≤ N ∧ ε < (F n : ℝ) / (Nat.totient n : ℝ)} : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
    intro ε hε
    let m : ℕ := max 1 ⌈1 / ε⌉₊
    have hm1 : 1 ≤ m := le_max_left 1 _
    have hm_ge : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈1 / ε⌉₊)
    obtain ⟨N_m, hN_m⟩ := hS_small m
    let U : ℕ := max 1 (max N_one N_m)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let k : ℕ := max 1 ⌈2 / δ⌉₊
    have hk1 : 1 ≤ k := le_max_left 1 _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk_ge : 2 / δ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 / δ⌉₊)
    obtain ⟨N_S, hN_S⟩ := hS_zero k
    let N_U : ℕ := max 1 (⌈2 * ((U : ℝ) + 1) / δ⌉₊ + 1)
    refine ⟨max N_S N_U, fun N hN => ?_⟩
    have hNS : N_S ≤ N := (le_max_left _ _).trans hN
    have hNU : N_U ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := (le_max_left _ _).trans hNU
      exact_mod_cast (show 0 < N by omega)
    let A : Set ℕ := {n : ℕ | n ≤ N ∧ ε < (F n : ℝ) / (Nat.totient n : ℝ)}
    let B : Finset ℕ := (Finset.range U) ∪ (Finset.range (N + 1)).filter (fun u => u ∈ S)
    have hAB : A ⊆ (B : Set ℕ) := by
      intro n hn
      rcases hn with ⟨hnN, hnε⟩
      simp only [B, Finset.coe_union, Finset.coe_range, Finset.coe_filter, Set.mem_union,
        Set.mem_Iio, Set.mem_ofPred_eq, Finset.mem_range]
      by_cases hnU : n < U
      · exact Or.inl hnU
      · right
        refine ⟨by omega, ?_⟩
        by_contra hnS
        have hn1 : 1 ≤ n := (le_max_left _ _).trans (le_of_not_gt hnU)
        have hnOne : N_one ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_of_not_gt hnU))
        have hnM : N_m ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_of_not_gt hnU))
        have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hmw := hN_m n hnM hnS
        rw [← hF_eq n hnOne] at hmw
        have hdiv : (F n : ℝ) / (Nat.totient n : ℝ) ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ hphi_pos (by positivity : (0 : ℝ) < (m : ℝ))]
          linarith
        have h1m : 1 / (m : ℝ) ≤ ε := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
          have := (div_le_iff₀ hε).mp hm_ge
          linarith
        linarith
    have hncard_le : Set.ncard A ≤ B.card := by
      calc Set.ncard A ≤ Set.ncard (B : Set ℕ) := Set.ncard_le_ncard hAB B.finite_toSet
        _ = B.card := Set.ncard_coe_finset B
    have hB_le : B.card ≤ U + ((Finset.range N).filter (fun u => u ∈ S)).card + 1 := by
      have hsplit : ((Finset.range (N + 1)).filter (fun u => u ∈ S)).card ≤
          ((Finset.range N).filter (fun u => u ∈ S)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · omega
      have hu := Finset.card_union_le (Finset.range U) ((Finset.range (N + 1)).filter (fun u => u ∈ S))
      rw [Finset.card_range] at hu
      exact hu.trans (by omega)
    have hS_bd : (k : ℝ) * (((Finset.range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hN_S N hNS
    have hS_div : (((Finset.range N).filter (fun u => u ∈ S)).card : ℝ) / (N : ℝ) ≤ δ / 2 := by
      have h1 : (((Finset.range N).filter (fun u => u ∈ S)).card : ℝ) / (N : ℝ) ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ hNpos hk_pos]
        linarith
      have h2 : 1 / (k : ℝ) ≤ δ / 2 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
        have := (div_le_iff₀ hδ).mp hk_ge
        linarith
      exact h1.trans h2
    have hU_div : ((U : ℝ) + 1) / (N : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hNpos]
      have hNgt : 2 * ((U : ℝ) + 1) / δ < (N : ℝ) := by
        have hceil : 2 * ((U : ℝ) + 1) / δ ≤ (⌈2 * ((U : ℝ) + 1) / δ⌉₊ : ℝ) := Nat.le_ceil _
        have hlt : (⌈2 * ((U : ℝ) + 1) / δ⌉₊ : ℝ) < (N : ℝ) := by
          have : ⌈2 * ((U : ℝ) + 1) / δ⌉₊ + 1 ≤ N := (le_max_right _ _).trans hNU
          exact_mod_cast (show ⌈2 * ((U : ℝ) + 1) / δ⌉₊ < N by omega)
        linarith
      have := (div_lt_iff₀ hδ).mp hNgt
      linarith
    have htot : (Set.ncard A : ℝ) / (N : ℝ) < δ := by
      have h1 : (Set.ncard A : ℝ) ≤ ((U : ℝ) + 1) + (((Finset.range N).filter (fun u => u ∈ S)).card : ℝ) := by
        have : Set.ncard A ≤ U + ((Finset.range N).filter (fun u => u ∈ S)).card + 1 := hncard_le.trans hB_le
        have hcast : (Set.ncard A : ℝ) ≤ ((U + ((Finset.range N).filter (fun u => u ∈ S)).card + 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at hcast
        linarith
      calc (Set.ncard A : ℝ) / (N : ℝ)
          ≤ (((U : ℝ) + 1) + (((Finset.range N).filter (fun u => u ∈ S)).card : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right h1 hNpos.le
        _ = ((U : ℝ) + 1) / (N : ℝ) + (((Finset.range N).filter (fun u => u ∈ S)).card : ℝ) / (N : ℝ) :=
            (add_div _ _ _)
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
    exact htot
  have hfreq := hProp F hF1 hF_top hF_dens ((C : ℝ) + 1)
  obtain ⟨x, hx_ge, hx_big⟩ := Filter.frequently_atTop.mp hfreq (max 1 (max N_one N_hit))
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx_ge
  have hxOne : N_one ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx_ge)
  have hxHit : N_hit ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx_ge)
  have hFx_eq : F x = w x := hF_eq x hxOne
  have hFx_pos : (0 : ℝ) < (F x : ℝ) := by exact_mod_cast (show 0 < F x by have := hF1 x; omega)
  have hset_eq : {n : ℕ | (x : ℝ) < (n : ℝ) + (Nat.totient n : ℝ) ∧
      (n : ℝ) + (Nat.totient n : ℝ) < (x : ℝ) + (F x : ℝ)} =
      (((Finset.Icc 1 ⌈(x : ℝ) + (F x : ℝ)⌉₊).filter
        (fun n : ℕ => (x : ℝ) < (n : ℝ) + (Nat.totient n : ℝ) ∧
          (n : ℝ) + (Nat.totient n : ℝ) < (x : ℝ) + (F x : ℝ)) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨?_, ?_⟩, hlo, hhi⟩
      · by_contra hn0
        have hn_eq : n = 0 := by omega
        subst hn_eq
        simp only [Nat.cast_zero, Nat.totient_zero, add_zero] at hlo
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
        linarith
      · have hn_le : (n : ℝ) ≤ (x : ℝ) + (F x : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.totient n)]
        have hceil : ⌈(x : ℝ) + (F x : ℝ)⌉₊ = x + F x := by
          rw [← Nat.cast_add, Nat.ceil_natCast]
        rw [hceil]
        have : (n : ℝ) ≤ ((x + F x : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨hlo, hhi⟩
  have hncard_eq : Set.ncard {n : ℕ | (x : ℝ) < (n : ℝ) + (Nat.totient n : ℝ) ∧
      (n : ℝ) + (Nat.totient n : ℝ) < (x : ℝ) + (F x : ℝ)} =
      Erdos122.hits (fun n : ℕ => (Nat.totient n : ℝ)) x (w x) := by
    rw [hset_eq, Set.ncard_coe_finset, hFx_eq]
    rfl
  have hhits_le : (Erdos122.hits (fun n : ℕ => (Nat.totient n : ℝ)) x (w x) : ℝ) ≤ (C : ℝ) * (F x : ℝ) := by
    rw [hFx_eq]
    exact_mod_cast hN_hit x hxHit
  rw [hncard_eq] at hx_big
  have hle_C : (Erdos122.hits (fun n : ℕ => (Nat.totient n : ℝ)) x (w x) : ℝ) / (F x : ℝ) ≤ (C : ℝ) :=
    (div_le_iff₀ hFx_pos).mpr hhits_le
  linarith

end
