import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

noncomputable section

namespace M847f.Const

open Finset

def wheel : ℕ := 614889782588491410
def M : ℕ := 11599872
def R : ℕ := 32768
def Q : ℕ := 2 ^ 96
def Q56 : ℕ := 2 ^ 56
def B : ℕ := 2 ^ 34
def r0 : ℕ := 1405
def off : ℕ := r0 * R
def nRows : ℕ := 6938
def lenB : ℕ := nRows * R
def L : ℕ := 632 * R
def LP : ℕ := 131072
def cRows : ℕ := 3792
def Lc : ℕ := 1264 * 8192
def cLen : ℕ := 3 * Lc
def jMin : ℕ := 320516306
def jMax : ℕ := 376799238
def nGrid : ℕ := (jMax - jMin) / 2 + 1
def Dmax : ℕ := 7500
def alpha47 : ℝ := (1605264998400 : ℝ) / 11573306655157
def err47 : ℝ := (34816 : ℝ) / 25
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b
def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b ^ i
def conv (f g : ℕ → ℕ) (i : ℕ) : ℕ := ∑ v ∈ antidiagonal i, f v.1 * g v.2

end M847f.Const

end

-- ==================== m7e_core.lean ====================

/-!
Core mathematical backbone for the single-lane rough Linnik decomposition
of Chebyshev's `psi(x)` with wheel `W = 37# = 7420738134810` on `[10^12, 10^13]`.
-/

noncomputable section

namespace M847f.LogSplit
open M847f.Const

open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

abbrev AF := ArithmeticFunction ℝ

def D (f : AF) : AF := f.pmul ArithmeticFunction.log

theorem deriv_sub (f g : AF) : D (f - g) = D f - D g := by
  ext n
  simp [D, ArithmeticFunction.pmul_apply, sub_mul]

theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [D, ArithmeticFunction.pmul_apply, ArithmeticFunction.one_apply, hn]

theorem deriv_mul (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D, ArithmeticFunction.pmul_apply, ArithmeticFunction.add_apply,
    ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0

theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i, j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i < a
  · rw [hf i hi, zero_mul]
  · have hj : j < b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj, mul_zero]

theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have : n = 0 := by omega
  simp [this]

theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn
  simp [D, ArithmeticFunction.pmul_apply, h _ hn]

def shortFactors (f : AF) (B : ℕ) : AF :=
  ⟨fun n => if n ≤ B then f n else 0, by simp⟩

def largeFactors (f : AF) (B : ℕ) : AF := f - shortFactors f B

private theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B + 1) := by
  intro n hn
  have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0
  simp [h]

theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F * U = 1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B + 1) * (B + 1)) :
    (D F * U) n = (D (shortFactors F B) * V) n + D (U * largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U * T
  have hs : S = F - T := by dsimp [S, T, largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF, deriv_one] at diff
  have cancel : D U * F = -(D F * U) := by linear_combination -diff
  have dQ : D Q * F = D T - (D F * U) * T := by
    calc
      _ = (D U * F) * T + (F * U) * D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel, hF]; ring
  have fact : (D F * U - D Q) * S - D S = D Q * T := by
    rw [hs, deriv_sub]
    calc
      _ = (D F) * (F * U) - (D F * U) * T - D Q * F + D Q * T - D F + D T := by ring
      _ = _ := by rw [hF, dQ]; ring
  have identity : D F * U - D Q - D S * V = D Q * T * V := by
    calc
      _ = (D F * U - D Q) * (S * V) - D S * V := by
        change _ = _ * (shortFactors F B * V) - _; rw [hS]; ring
      _ = ((D F * U - D Q) * S - D S) * V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B + 1) := above_large F B
  have hQ : above Q (B + 1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q * T * V) ((B + 1) * (B + 1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F * U) n - D Q n - (D S * V) n = (D Q * T * V) n at e
  rw [hzero n hn] at e
  change (D F * U) n = (D S * V) n + D Q n
  linarith only [e]

def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

private theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a * b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [if_pos ha, if_pos hb]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
      simp [rough, hb]
    · simp [rough, ha]

private theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]

private theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n =
    (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n = 0 <;> simp [h, hn]

theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B + 1) * (B + 1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B) * V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors, rough, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨_, inv, ?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative, ← rough_mul, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq


def wheelPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

theorem wheel_eq_prod : wheel = wheelPrimes.prod := by decide

theorem wheelPrimes_prime : ∀ p ∈ wheelPrimes, Nat.Prime p := by
  have chk : wheelPrimes.all (fun p => decide p.Prime) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp chk p hp)

def atoms (B : ℕ) : AF := shortFactors (rough wheel ζ) B - 1

theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 53 := by
  have small : ∀ k : Fin 53, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n = 1 := small ⟨n, hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]

private theorem above_pow {A : AF} (ha : above A 53) (k : ℕ) :
    above (A ^ k) (53 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

private theorem power_rule (A : AF) (k : ℕ) :
    D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring

private theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A ^ k) n = 1 / ((k : ℝ) + 1) * Real.log n * (A ^ (k + 1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j : ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A ^ (k + 1)) n * Real.log n = ((k + 1 : ℕ) : ℝ) * (D A * A ^ k) n at h
  push_cast at h
  field_simp
  linarith only [h]

theorem short_expansion (B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough wheel ζ) B * V = 1) (n : ℕ) (hn : n < 53 ^ 9) :
    (D (shortFactors (rough wheel ζ) B) * V) n =
      ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B ^ (k + 1)) n := by
  let A := atoms B
  let G : AF := 1 - A + A ^ 2 - A ^ 3 + A ^ 4 - A ^ 5 + A ^ 6 - A ^ 7
  have ha : above A 53 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel ζ) B) := by
    dsimp [A, atoms]; rw [deriv_sub, deriv_one, sub_zero]
  have hAV : (1 + A) * V = 1 := by simpa [A, atoms] using hV
  have hpoly : G * (1 + A) = 1 - A ^ 8 := by dsimp [G]; ring
  have diff : D A * V - D A * G = D A * A ^ 8 * V := by
    calc
      _ = D A * V - D A * G * ((1 + A) * V) := by rw [hAV, mul_one]
      _ = D A * (1 - G * (1 + A)) * V := by ring
      _ = _ := by rw [hpoly]; ring
  have hz : above (D A * A ^ 8 * V) (53 ^ 9) := by
    simpa only [Nat.mul_one, show 53 * 53 ^ 8 = (53 : ℕ) ^ 9 by decide] using
      above_mul (above_mul (above_D ha) (above_pow ha 8)) (above_one V)
  have hz' := hz n (by omega)
  have point := congrArg (fun f : AF => f n) diff
  change (D A * V) n - (D A * G) n = (D A * A ^ 8 * V) n at point
  rw [hz', sub_eq_zero] at point
  rw [← hD, point]
  calc
    _ = ∑ k ∈ range 8, (-1 : ℝ) ^ k * (D A * A ^ k) n := by
      simp only [G, mul_add, mul_sub, mul_one, add_apply, sub_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coefficient]
      dsimp [A]
      ring

private theorem prime_power_sum_le (p x : ℕ) (hp : Nat.Prime p) (hx : 1 ≤ x) :
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), (Λ n : ℝ)) ≤ Real.log x := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  let K := Nat.log p x
  have hsub : ((Finset.Icc 1 x).filter (fun n => p ∣ n ∧ Λ n ≠ 0)) ⊆
      (Finset.Icc 1 K).image (fun k => p ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hpdvd, hnz⟩ := hn
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz
    obtain ⟨q, k, hq, hk, hqk⟩ := hpp
    have hqp : q.Prime := hq.nat_prime
    have hqeq : p = q := by
      have hdvd : p ∣ q ^ k := hqk ▸ hpdvd
      exact (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdvd)
    subst hqeq
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, hqk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (hqk ▸ hnx)
  have hsum_eq : (∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), (Λ n : ℝ)) =
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ Λ n ≠ 0), (Λ n : ℝ) := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    · simp only [Finset.mem_filter] at hn hnot
      by_contra hne
      exact hnot ⟨hn.1, hn.2, hne⟩
  rw [hsum_eq]
  calc
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ Λ n ≠ 0), (Λ n : ℝ))
        ≤ ∑ n ∈ (Finset.Icc 1 K).image (fun k => p ^ k), (Λ n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (Λ (p ^ k) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ k ∈ Finset.Icc 1 K, Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          exact ArithmeticFunction.vonMangoldt_apply_pow hk0 |>.trans
            (ArithmeticFunction.vonMangoldt_apply_prime hp)
    _ = (K : ℝ) * Real.log (p : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ = Real.log ((p ^ K : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log (x : ℝ) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast Nat.pow_log_le_self p (by omega : x ≠ 0)

theorem smooth_vonMangoldt_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ n ∈ (Finset.range (x + 1)).filter (fun n => ¬ n.Coprime wheel), (Λ n : ℝ)) ≤
      15 * Real.log (x : ℝ) := by
  have hsub : (Finset.range (x + 1)).filter (fun n => ¬ n.Coprime wheel) ⊆
      insert 0 (wheelPrimes.toFinset.biUnion (fun p => (Finset.Icc 1 x).filter (fun n => p ∣ n))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    by_cases h0 : n = 0
    · simp [h0]
    · apply Finset.mem_insert_of_mem
      have hex : ∃ p ∈ wheelPrimes, p ∣ n := by
        by_contra! hno
        apply hn.2
        rw [wheel_eq_prod]
        have : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → (∀ p ∈ l, ¬ p ∣ n) → n.Coprime l.prod := by
          intro l
          induction l with
          | nil => intro _ _; simp
          | cons q qs ih =>
            intro hqp hqn
            have hq : Nat.Prime q := hqp q (List.mem_cons_self ..)
            have hcq : n.Coprime q := (Nat.coprime_comm.trans hq.coprime_iff_not_dvd).mpr
              (hqn q (List.mem_cons_self ..))
            have hcs : n.Coprime qs.prod := ih (fun r hr => hqp r (List.mem_cons_of_mem _ hr))
              (fun r hr => hqn r (List.mem_cons_of_mem _ hr))
            rw [List.prod_cons]
            exact Nat.Coprime.mul_right hcq hcs
        exact this wheelPrimes wheelPrimes_prime hno
      obtain ⟨p, hp, hpdvd⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpdvd⟩⟩
  have hzero_not : (0 : ℕ) ∉ wheelPrimes.toFinset.biUnion
      (fun p => (Finset.Icc 1 x).filter (fun n => p ∣ n)) := by
    simp
  calc
    (∑ n ∈ (Finset.range (x + 1)).filter (fun n => ¬ n.Coprime wheel), (Λ n : ℝ))
        ≤ ∑ n ∈ insert 0 (wheelPrimes.toFinset.biUnion
            (fun p => (Finset.Icc 1 x).filter (fun n => p ∣ n))), (Λ n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ n ∈ wheelPrimes.toFinset.biUnion
          (fun p => (Finset.Icc 1 x).filter (fun n => p ∣ n)), (Λ n : ℝ) := by
          rw [Finset.sum_insert hzero_not, ArithmeticFunction.map_zero, zero_add]
    _ ≤ ∑ p ∈ wheelPrimes.toFinset, ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), (Λ n : ℝ) := by
          classical
          induction wheelPrimes.toFinset using Finset.induction_on with
          | empty => simp
          | insert p s hps ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hps]
            have hle : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n) ∪
                s.biUnion (fun q => (Finset.Icc 1 x).filter (fun n => q ∣ n)), (Λ n : ℝ) ≤
                (∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), (Λ n : ℝ)) +
                (∑ n ∈ s.biUnion (fun q => (Finset.Icc 1 x).filter (fun n => q ∣ n)), (Λ n : ℝ)) := by
              rw [← Finset.sum_union_inter]
              have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n) ∩
                  s.biUnion (fun q => (Finset.Icc 1 x).filter (fun n => q ∣ n)), (Λ n : ℝ) :=
                Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              linarith
            exact hle.trans (add_le_add_right ih _)
    _ ≤ ∑ _p ∈ wheelPrimes.toFinset, Real.log (x : ℝ) :=
          Finset.sum_le_sum fun p hp =>
            prime_power_sum_le p x (wheelPrimes_prime p (List.mem_toFinset.mp hp)) hx
    _ = (wheelPrimes.toFinset.card : ℝ) * Real.log (x : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 15 * Real.log (x : ℝ) := by
          have hc : wheelPrimes.toFinset.card = 15 := by decide
          rw [hc]
          norm_num

theorem psi_nat_eq_rough_add_smooth (x : ℕ) :
    Chebyshev.psi (x : ℝ) =
      (∑ n ∈ Finset.range (x + 1), rough wheel ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.range (x + 1)).filter (fun n => ¬ n.Coprime wheel), (Λ n : ℝ)) := by
  have hpsi : Chebyshev.psi (x : ℝ) = ∑ n ∈ Finset.range (x + 1), (Λ n : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    have hset : Finset.range (x + 1) = insert 0 (Finset.Ioc 0 x) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hpsi]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (x + 1))
    (fun n => n.Coprime wheel) (fun n => (Λ n : ℝ))).symm
  rw [hsplit]
  congr 1
  rw [Finset.sum_filter]
  rfl

end M847f.LogSplit

namespace M847f.BinTransfer
open M847f.Const

open Finset M847f.LogSplit
open scoped Polynomial

abbrev Atom (B : ℕ) := {a : Fin (B + 1) // 1 < a.val ∧ a.val.Coprime wheel}
def value {B : ℕ} (a : Atom B) : ℕ := a.val.val
theorem value_pos {B : ℕ} (a : Atom B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
abbrev Tuple (B k : ℕ) := Fin k → Atom B
def product {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, value (t i)
def index {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (value (t i))

private def point (m : ℕ+) : AF :=
  ⟨fun n => if (m : ℕ) = n then 1 else 0, by simp [m.property.ne']⟩

private theorem point_mul (m n : ℕ+) : point (m * n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m : ℕ) * n = x then (1 : ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m : ℕ) = p.1 then 1 else 0) * (if (n : ℕ) = p.2 then 1 else 0)
  by_cases h : (m : ℕ) * n = x
  · subst x
    have hm : ((m : ℕ), (n : ℕ)) ∈ ((m : ℕ) * n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u, v⟩ _ hne
      by_cases hu : (m : ℕ) = u
      · have hv : (n : ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    have hprod : u * v = x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m : ℕ) = u
    · have hv : (n : ℕ) ≠ v := fun hv => h (by simpa [hu, hv] using hprod)
      simp [hv]
    · simp [hu]

private def pointHom : ℕ+ →* AF where
  toFun := point
  map_one' := by ext n; simp [point, ArithmeticFunction.one_apply, eq_comm]
  map_mul' := point_mul

private def atomPos {B : ℕ} (a : Atom B) : ℕ+ := ⟨value a, value_pos a⟩

private theorem sum_at {ι : Type*} (S : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, ArithmeticFunction.add_apply, ih]

private theorem atoms_eq (B : ℕ) (hB : 1 ≤ B) :
    atoms B = ∑ a : Atom B, pointHom (atomPos a) := by
  classical
  ext n
  rw [sum_at]
  change (if n ≤ B then if n.Coprime wheel then (ArithmeticFunction.zeta : AF) n else 0 else 0) -
      (1 : AF) n = ∑ a : Atom B, if value a = n then (1 : ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime wheel
  · let a : Atom B := ⟨⟨n, by omega⟩, hn.1, hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a, value, hn.2.1, hn.2.2, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb
      apply if_neg
      intro he
      exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n = 0
      · simp [h0]
      by_cases h1 : n = 1
      · simp [h1, hB, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _
      apply if_neg
      rintro rfl
      exact hn ⟨a.prop.1, by have h := a.val.isLt; unfold value; omega, a.prop.2⟩

theorem power_as_tuples (B k n : ℕ) (hB : 1 ≤ B) :
    (atoms B ^ k) n = ∑ t : Tuple B k, if product t = n then (1 : ℝ) else 0 := by
  rw [atoms_eq B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_prod]
  change (if ((∏ i, atomPos (t i) : ℕ+) : ℕ) = n then (1 : ℝ) else 0) = _
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1 : ℝ) else 0) = _
  rw [map_prod]
  rfl

theorem weighted_power_as_tuples (B k x : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ Finset.range (x + 1), Real.log n * (atoms B ^ k) n) =
      ∑ t : Tuple B k, if product t ≤ x then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

def binPoly (B : ℕ) (bin : ℕ → ℕ) : ℕ[X] :=
  ∑ a : Atom B, (Polynomial.X : ℕ[X]) ^ bin (value a)

def count (B : ℕ) (bin : ℕ → ℕ) (k i : ℕ) : ℕ :=
  (binPoly B bin ^ k).coeff i

theorem count_tuples (B : ℕ) (bin : ℕ → ℕ) (k i : ℕ) :
    count B bin k i = ∑ t : Tuple B k, if index bin t = i then 1 else 0 := by
  classical
  unfold count binPoly
  have expand := Fintype.sum_pow (fun a : Atom B => (Polynomial.X : ℕ[X]) ^ bin (value a)) k
  rw [expand, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
  by_cases hi : i = index bin t
  · simp [hi, index]
  · have hne : index bin t ≠ i := fun h => hi h.symm
    change (if i = index bin t then 1 else 0) = if index bin t = i then 1 else 0
    rw [ite_eq_right hi, ite_eq_right hne]

theorem weighted_counts (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count B bin k i : ℝ) =
      ∑ t : Tuple B k, if index bin t ∈ S then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Finset.sum_ite_eq]

/-- Unified log-bin soundness for shifted and optionally coarsened bins (stride `s ≥ 1`). -/
def binGood (B : ℕ) (bin : ℕ → ℕ) (M off s : ℕ) (eps : ℝ) : Prop :=
  ∀ a : Atom B,
    ((off + s * bin (value a) : ℕ) - eps) / (M : ℝ) ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((off + s * bin (value a) + s : ℕ) : ℝ) / (M : ℝ)

def lowWeight (M off s k : ℕ) (eps : ℝ) (i : ℕ) : ℝ :=
  (((k * off + s * i : ℕ) : ℝ) - (k : ℝ) * eps) / (M : ℝ)

def highWeight (M off s k : ℕ) (i : ℕ) : ℝ :=
  (((k * off + s * i + k * s : ℕ) : ℝ)) / (M : ℝ)

theorem log_bounds {B M off s k : ℕ} {eps : ℝ} {bin : ℕ → ℕ} (hM : 0 < M)
    (good : binGood B bin M off s eps) (t : Tuple B k) :
    lowWeight M off s k eps (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight M off s k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have lo := Finset.sum_le_sum (s := univ) (fun i _ => (good (t i)).1)
  have hi := Finset.sum_le_sum (s := univ) (fun i _ => (good (t i)).2)
  rw [← hlog] at lo hi
  simp only [← Finset.sum_div, Nat.cast_add, Nat.cast_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at lo hi
  simp only [lowWeight, highWeight, index, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  constructor
  · exact le_trans (by apply div_le_div_of_nonneg_right _ hMpos.le; linarith) lo
  · exact le_trans hi (by apply div_le_div_of_nonneg_right _ hMpos.le; linarith)

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ => value_pos (t i)

/-- Single-lane weighted power bounds supporting both fine (`s = 1`) and coarsened (`s > 1`) bins. -/
theorem weighted_power_bounds {B M off s k x j : ℕ} {eps : ℝ}
    (hB : 1 ≤ B) (hM : 0 < M) (hs : 0 < s) (hx : 0 < x)
    (heps : (k : ℝ) * eps < 1 / 4)
    {bin : ℕ → ℕ} (good : binGood B bin M off s eps)
    (lo : ((j : ℝ) + 1 / 4) / (M : ℝ) ≤ Real.log x)
    (hi : Real.log x ≤ ((j : ℝ) + 3 / 4) / (M : ℝ)) :
    let mass := ∑ n ∈ Finset.range (x + 1), Real.log n * (atoms B ^ k) n
    let S_lo := (Finset.range (j + 1)).filter (fun i => k * off + s * i + k * s ≤ j)
    let S_hi := (Finset.range (j + 1)).filter (fun i => k * off + s * i ≤ j)
    (∑ i ∈ S_lo, lowWeight M off s k eps i * (count B bin k i : ℝ)) ≤ mass ∧
      mass ≤ ∑ i ∈ S_hi, highWeight M off s k i * (count B bin k i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples B k x hB, weighted_counts, weighted_counts]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have transfer (t : Tuple B k) :
      (k * off + s * index bin t + k * s ≤ j → product t ≤ x) ∧
      (product t ≤ x → k * off + s * index bin t ≤ j) := by
    have hh := log_bounds hM good t
    have hp : (0 : ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : ((k * off + s * index bin t + k * s : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        have h1 : highWeight M off s k (index bin t) ≤ (j : ℝ) / (M : ℝ) := by
          unfold highWeight
          exact div_le_div_of_nonneg_right hr hMpos.le
        have h2 : (j : ℝ) / (M : ℝ) ≤ ((j : ℝ) + 1 / 4) / (M : ℝ) := by
          apply div_le_div_of_nonneg_right (by linarith) hMpos.le
        linarith only [hh.2, h1, h2, lo]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t : ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j : ℝ) + 1 ≤ ((k * off + s * index bin t : ℕ) : ℝ) := by
        exact_mod_cast (show j + 1 ≤ k * off + s * index bin t by omega)
      have hbad : ((j : ℝ) + 3 / 4) / (M : ℝ) < lowWeight M off s k eps (index bin t) := by
        unfold lowWeight
        exact div_lt_div_of_pos_right (by linarith only [hr, heps]) hMpos
      linarith only [hh.1, HL, hi, hbad]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : k * off + s * index bin t + k * s ≤ j
    · have hidx : index bin t ≤ j := by
        have h1 : index bin t ≤ s * index bin t := Nat.le_mul_of_pos_left _ hs
        omega
      simp [H, hidx, (transfer t).1 H, (log_bounds hM good t).1]
    · split_ifs <;> first
        | omega
        | exact Real.log_nonneg (by exact_mod_cast product_pos t)
        | simp_all
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds hM good t).2
    · exfalso
      have hle := (transfer t).2 h
      have hidx : index bin t ≤ j := by
        have h1 : index bin t ≤ s * index bin t := Nat.le_mul_of_pos_left _ hs
        omega
      exact h' ⟨hidx, hle⟩
    · unfold highWeight; positivity
    · rfl

end M847f.BinTransfer

end

-- ==================== m7e_abel_block.lean ====================

/-!
Single-lane Abel summation (`M847f.LogAbel`), large-term grouping (`M847f.LargeGrouped`),
and block-chunked GMP `Nat.mul` polynomial convolution with `Profile` overflow certification
(`M847f.BlockMul`).
-/

noncomputable section

namespace M847f.LogAbel
open M847f.Const

open MeasureTheory Finset intervalIntegral
open scoped Interval

def count (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (hlog : 0 ≤ L + Real.log u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ * t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * c k) -
      ((L + Real.log u) * ρ * u - (L + Real.log b) * count c b - ρ * (u - b))| ≤
      E * (L + Real.log u + Real.log (u / b)) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L + Real.log t) = fun t => t⁻¹ := by
    ext t
    simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f := fun t : ℝ => L + Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L + Real.log u) * count c u - (L + Real.log b) * count c b -
    ∫ t in b..u, t⁻¹ * count c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹ * count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E * t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ - E * t⁻¹ ≤ t⁻¹ * count c t ∧ t⁻¹ * count c t ≤ ρ + E * t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low, high⟩
    have pos := hb.trans_le ht.1
    have hcanc : t * t⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    have hid : ρ * (t * t⁻¹) = ρ := by rw [hcanc, mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E * t⁻¹) = E * Real.log (u / b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu, le_rfl⟩) with ⟨low, high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog, ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog, ilo]⟩

end M847f.LogAbel

namespace M847f.BlockMul
open M847f.Const

open Finset


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_sum {ι : Type*} (S : Finset ι) (b n : ℕ) (f : ι → ℕ → ℕ) :
    ∑ s ∈ S, word b n (f s) = word b n (fun i => ∑ s ∈ S, f s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [word]
  | insert a s has ih =>
    rw [Finset.sum_insert has, ih, word_add]
    apply word_congr
    intro i _
    rw [Finset.sum_insert has]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (_hb : 0 < b) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b ^ n) b]
    omega


/-- Exact packed-word multiplication equals packed Cauchy convolution (no carry assumptions needed!). -/
theorem word_mul_eq_conv (b n m : ℕ) (f g : ℕ → ℕ) :
    word b n f * word b m g =
      word b (n + m) (fun k => ∑ v ∈ antidiagonal k,
        (if v.1 < n then f v.1 else 0) * (if v.2 < m then g v.2 else 0)) := by
  unfold word
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ x ∈ range n ×ˢ range m,
      (f x.1 * b ^ x.1) * (g x.2 * b ^ x.2) = (f x.1 * g x.2) * b ^ (x.1 + x.2) := by
    intro x _; rw [pow_add]; ring
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ x ∈ range n ×ˢ range m, x.1 + x.2 ∈ range (n + m) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hfib : ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
      f x.1 * g x.2 * b ^ (x.1 + x.2) =
      ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
      f x.1 * g x.2 * b ^ k :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [hfib, ← Finset.sum_mul]
  congr 1
  have hsub : (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k) ⊆ antidiagonal k := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
  have hite : ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k), f x.1 * g x.2 =
      ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
        (if x.1 < n then f x.1 else 0) * (if x.2 < m then g x.2 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    simp [hx.1.1, hx.1.2]
  rw [hite]
  apply Finset.sum_subset hsub
  intro x hx hnot
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
  have hk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < n
  · have h2 : ¬ x.2 < m := fun h2 => hnot ⟨⟨h1, h2⟩, hk⟩
    simp [h2]
  · simp [h1]

/-- Chunk-level half extraction of a single `L`-by-`L` packed word product (when no lane overflows `b`). -/
theorem chunk_mul_halves {b L : ℕ} (hb : 0 < b) (f g : ℕ → ℕ)
    (hcarry : ∀ k < 2 * L,
      (∑ v ∈ antidiagonal k, (if v.1 < L then f v.1 else 0) * (if v.2 < L then g v.2 else 0)) < b) :
    let h := fun k => ∑ v ∈ antidiagonal k, (if v.1 < L then f v.1 else 0) * (if v.2 < L then g v.2 else 0)
    (word b L f * word b L g) % b ^ L = word b L h ∧
    (word b L f * word b L g) / b ^ L = word b L (fun r => h (L + r)) := by
  intro h
  have hmul : word b L f * word b L g = word b (L + L) h := word_mul_eq_conv b L L f g
  have hlow : word b L h < b ^ L := word_bound b L h hb (fun k hk => hcarry k (by omega))
  rw [hmul, word_split b L L h]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hlow, zero_add]

/-- Block-chunked convolution of two chunked sequences: exact equality to the `t`-th output chunk! -/
theorem block_chunk_conv_eq {b L : ℕ} (hb : 0 < b) (hL : 0 < L) (f g : ℕ → ℕ)
    (nA nB : ℕ) (hfz : ∀ i, nA * L ≤ i → f i = 0) (hgz : ∀ i, nB * L ≤ i → g i = 0)
    (hcarry : ∀ i, conv f g i < b) (t : ℕ) :
    let A := fun p => word b L (fun r => f (L * p + r))
    let B := fun q => word b L (fun r => g (L * q + r))
    let loPart := ∑ pq ∈ (antidiagonal t).filter (fun pq => pq.1 < nA ∧ pq.2 < nB),
      (A pq.1 * B pq.2) % b ^ L
    let hiPart := if t = 0 then 0 else
      ∑ pq ∈ (antidiagonal (t - 1)).filter (fun pq => pq.1 < nA ∧ pq.2 < nB),
        (A pq.1 * B pq.2) / b ^ L
    loPart + hiPart = word b L (fun r => conv f g (L * t + r)) := by
  intro A B loPart hiPart
  -- For any (p, q), the sub-convolution h_{p,q}(k) <= conv f g (L*(p+q) + k) < b!
  let hsub (p q k : ℕ) : ℕ :=
    ∑ v ∈ antidiagonal k,
      (if v.1 < L then f (L * p + v.1) else 0) * (if v.2 < L then g (L * q + v.2) else 0)
  have hsub_le (p q k : ℕ) : hsub p q k ≤ conv f g (L * (p + q) + k) := by
    unfold hsub conv
    let phi : ℕ × ℕ → ℕ × ℕ := fun v => (L * p + v.1, L * q + v.2)
    have hsum_eq :
        (∑ v ∈ antidiagonal k,
          (if v.1 < L then f (L * p + v.1) else 0) * (if v.2 < L then g (L * q + v.2) else 0)) =
        ∑ v ∈ (antidiagonal k).filter (fun v => v.1 < L ∧ v.2 < L),
          f (L * p + v.1) * g (L * q + v.2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h1 : v.1 < L <;> by_cases h2 : v.2 < L <;> simp [h1, h2]
    rw [hsum_eq]
    have hinj : Set.InjOn phi ↑((antidiagonal k).filter (fun v => v.1 < L ∧ v.2 < L)) := by
      intro x _ y _ hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      dsimp [phi] at h1 h2
      exact Prod.ext (by omega) (by omega)
    rw [← Finset.sum_image (f := fun u : ℕ × ℕ => f u.1 * g u.2) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvk := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hv).1
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    dsimp [phi]
    linarith
  have hpair (p q : ℕ) :
      (A p * B q) % b ^ L = word b L (fun r => hsub p q r) ∧
      (A p * B q) / b ^ L = word b L (fun r => hsub p q (L + r)) :=
    chunk_mul_halves hb (fun r => f (L * p + r)) (fun r => g (L * q + r))
      (fun k _ => (hsub_le p q k).trans_lt (hcarry _))
  -- Rewrite loPart and hiPart as words!
  have hlo : loPart = word b L (fun r =>
      ∑ pq ∈ (antidiagonal t).filter (fun pq => pq.1 < nA ∧ pq.2 < nB), hsub pq.1 pq.2 r) := by
    dsimp [loPart]
    rw [Finset.sum_congr rfl (fun pq _ => (hpair pq.1 pq.2).1), word_sum]
  have hhi : hiPart = word b L (fun r =>
      if t = 0 then 0 else
        ∑ pq ∈ (antidiagonal (t - 1)).filter (fun pq => pq.1 < nA ∧ pq.2 < nB),
          hsub pq.1 pq.2 (L + r)) := by
    dsimp [hiPart]
    by_cases ht : t = 0
    · simp [ht, word]
    · simp only [ht, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun pq _ => (hpair pq.1 pq.2).2), word_sum]
  rw [hlo, hhi, word_add]
  apply word_congr
  intro r hr
  -- Show for each r < L: sum of lo + hi sub-convolutions = conv f g (L * t + r)!
  -- Fiberwise partition antidiagonal (L * t + r) by (v.1 / L, v.2 / L) ∈ bands t!
  let i := L * t + r
  have hidiv : i / L = t := by
    dsimp [i]; rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]
  have himod : i % L = r := by
    dsimp [i]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  let B0 := (antidiagonal t).filter (fun pq => pq.1 < nA ∧ pq.2 < nB)
  let B1 := if t = 0 then ∅ else (antidiagonal (t - 1)).filter (fun pq => pq.1 < nA ∧ pq.2 < nB)
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro pq h0 h1
    by_cases ht : t = 0
    · simp [B1, ht] at h1
    · simp only [B0, B1, ht, ↓reduceIte, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h0 h1
      omega
  have hband_eq : ∀ pq ∈ B0, hsub pq.1 pq.2 r =
      ∑ v ∈ (antidiagonal i).filter (fun v => (v.1 / L, v.2 / L) = pq), f v.1 * g v.2 := by
    intro pq hpq
    have hpqt : pq.1 + pq.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hpq).1
    unfold hsub
    have hfilt :
        (∑ v ∈ antidiagonal r,
          (if v.1 < L then f (L * pq.1 + v.1) else 0) * (if v.2 < L then g (L * pq.2 + v.2) else 0)) =
        ∑ v ∈ (antidiagonal r).filter (fun v => v.1 < L ∧ v.2 < L),
          f (L * pq.1 + v.1) * g (L * pq.2 + v.2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h1 : v.1 < L <;> by_cases h2 : v.2 < L <;> simp [h1, h2]
    rw [hfilt]
    refine Finset.sum_bij (fun v _ => (L * pq.1 + v.1, L * pq.2 + v.2)) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvr, hv1, hv2⟩ := Finset.mem_filter.mp hv
      have hvsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hvr
      refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, Prod.ext ?_ ?_⟩
      · dsimp [i]; nlinarith
      · dsimp only; rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hv1, Nat.add_zero]
      · dsimp only; rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hv2, Nat.add_zero]
    · intro u _ v _ huv
      have h1 := congrArg Prod.fst huv
      have h2 := congrArg Prod.snd huv
      exact Prod.ext (by omega) (by omega)
    · intro u hu
      obtain ⟨hui, hupq⟩ := Finset.mem_filter.mp hu
      have husum := Finset.HasAntidiagonal.mem_antidiagonal.mp hui
      have hu1 : u.1 / L = pq.1 := congrArg Prod.fst hupq
      have hu2 : u.2 / L = pq.2 := congrArg Prod.snd hupq
      have hd1 := Nat.div_add_mod u.1 L
      have hd2 := Nat.div_add_mod u.2 L
      refine ⟨(u.1 % L, u.2 % L), Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
        Nat.mod_lt _ hL, Nat.mod_lt _ hL⟩, Prod.ext ?_ ?_⟩
      · dsimp [i] at husum; nlinarith
      · rw [← hu1]; exact hd1
      · rw [← hu2]; exact hd2
    · intro _ _; rfl
  have hband1_eq : ∀ pq ∈ B1, hsub pq.1 pq.2 (L + r) =
      ∑ v ∈ (antidiagonal i).filter (fun v => (v.1 / L, v.2 / L) = pq), f v.1 * g v.2 := by
    intro pq hpq
    by_cases ht : t = 0
    · simp [B1, ht] at hpq
    · simp only [B1, ht, ↓reduceIte] at hpq
      have hpqt : pq.1 + pq.2 = t - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hpq).1
      unfold hsub
      have hfilt :
          (∑ v ∈ antidiagonal (L + r),
            (if v.1 < L then f (L * pq.1 + v.1) else 0) * (if v.2 < L then g (L * pq.2 + v.2) else 0)) =
          ∑ v ∈ (antidiagonal (L + r)).filter (fun v => v.1 < L ∧ v.2 < L),
            f (L * pq.1 + v.1) * g (L * pq.2 + v.2) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h1 : v.1 < L <;> by_cases h2 : v.2 < L <;> simp [h1, h2]
      rw [hfilt]
      refine Finset.sum_bij (fun v _ => (L * pq.1 + v.1, L * pq.2 + v.2)) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvr, hv1, hv2⟩ := Finset.mem_filter.mp hv
        have hvsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hvr
        refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, Prod.ext ?_ ?_⟩
        · dsimp [i]
          have : L * (pq.1 + pq.2) + L = L * t := by
            rw [hpqt]; cases t with | zero => contradiction | succ t' => simp [Nat.mul_succ]
          linarith
        · dsimp only; rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hv1, Nat.add_zero]
        · dsimp only; rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hv2, Nat.add_zero]
      · intro u _ v _ huv
        have h1 := congrArg Prod.fst huv
        have h2 := congrArg Prod.snd huv
        exact Prod.ext (by omega) (by omega)
      · intro u hu
        obtain ⟨hui, hupq⟩ := Finset.mem_filter.mp hu
        have husum := Finset.HasAntidiagonal.mem_antidiagonal.mp hui
        have hu1 : u.1 / L = pq.1 := congrArg Prod.fst hupq
        have hu2 : u.2 / L = pq.2 := congrArg Prod.snd hupq
        have hd1 := Nat.div_add_mod u.1 L
        have hd2 := Nat.div_add_mod u.2 L
        refine ⟨(u.1 % L, u.2 % L), Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
          Nat.mod_lt _ hL, Nat.mod_lt _ hL⟩, Prod.ext ?_ ?_⟩
        · dsimp [i] at husum
          have : L * (pq.1 + pq.2) + L = L * t := by
            rw [hpqt]; cases t with | zero => contradiction | succ t' => simp [Nat.mul_succ]
          nlinarith
        · rw [← hu1]; exact hd1
        · rw [← hu2]; exact hd2
      · intro _ _; rfl
  -- Combine B0 and B1 and match conv f g i!
  have hsecond : (if t = 0 then 0 else
      ∑ pq ∈ (antidiagonal (t - 1)).filter (fun pq => pq.1 < nA ∧ pq.2 < nB),
        hsub pq.1 pq.2 (L + r)) =
      ∑ pq ∈ B1, ∑ v ∈ (antidiagonal i).filter (fun v => (v.1 / L, v.2 / L) = pq), f v.1 * g v.2 := by
    by_cases ht : t = 0
    · simp [B1, ht]
    · simp only [ht, ↓reduceIte]
      have hB1 : B1 = (antidiagonal (t - 1)).filter (fun pq => pq.1 < nA ∧ pq.2 < nB) := by
        simp [B1, ht]
      rw [hB1]
      exact Finset.sum_congr rfl (fun pq hpq => hband1_eq pq (by simpa [hB1] using hpq))
  rw [Finset.sum_congr rfl (fun pq hpq => hband_eq pq hpq), hsecond, ← Finset.sum_union hdisj]
  -- Now compare with conv f g i via sum_fiberwise!
  unfold conv
  have hnz : (∑ v ∈ antidiagonal i, f v.1 * g v.2) =
      ∑ v ∈ (antidiagonal i).filter (fun v => v.1 < nA * L ∧ v.2 < nB * L), f v.1 * g v.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
    simp only [Finset.mem_filter] at hnot
    by_cases h1 : v.1 < nA * L
    · have h2 : nB * L ≤ v.2 := Nat.le_of_not_lt (fun h2 => hnot ⟨hv, h1, h2⟩)
      rw [hgz v.2 h2, mul_zero]
    · rw [hfz v.1 (Nat.le_of_not_lt h1), zero_mul]
  rw [hnz]
  have hmaps : ∀ v ∈ (antidiagonal i).filter (fun v => v.1 < nA * L ∧ v.2 < nB * L),
      (v.1 / L, v.2 / L) ∈ B0 ∪ B1 := by
    intro v hv
    obtain ⟨hvi, hv1, hv2⟩ := Finset.mem_filter.mp hv
    have hvsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hvi
    have hp : v.1 / L < nA := (Nat.div_lt_iff_lt_mul hL).mpr hv1
    have hq : v.2 / L < nB := (Nat.div_lt_iff_lt_mul hL).mpr hv2
    have hd1 := Nat.div_add_mod v.1 L
    have hd2 := Nat.div_add_mod v.2 L
    have hm1 : v.1 % L < L := Nat.mod_lt _ hL
    have hm2 : v.2 % L < L := Nat.mod_lt _ hL
    have hsum : L * (v.1 / L + v.2 / L) + (v.1 % L + v.2 % L) = L * t + r := by
      dsimp [i] at hvsum; linarith
    have hmul_inj : ∀ {a b c d : ℕ}, b < L → d < L → L * a + b = L * c + d → a = c := by
      intro a b c d hb' hd' heq'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : L * (a + 1) ≤ L * c := Nat.mul_le_mul_left L (by omega)
        rw [Nat.mul_succ] at this; omega
      · have : L * (c + 1) ≤ L * a := Nat.mul_le_mul_left L (by omega)
        rw [Nat.mul_succ] at this; omega
    by_cases hc : L ≤ v.1 % L + v.2 % L
    · have hsum1 : L * (v.1 / L + v.2 / L + 1) + (v.1 % L + v.2 % L - L) = L * t + r := by
        rw [Nat.mul_succ]
        have hsub : L + (v.1 % L + v.2 % L - L) = v.1 % L + v.2 % L := by omega
        linarith
      have heq : v.1 / L + v.2 / L + 1 = t := hmul_inj (by omega) hr hsum1
      have htnz : t ≠ 0 := by rw [← heq]; exact Nat.succ_ne_zero _
      apply Finset.mem_union_right
      simp only [B1, htnz, ↓reduceIte, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, hp, hq⟩
    · have heq : v.1 / L + v.2 / L = t := hmul_inj (by omega) hr hsum
      apply Finset.mem_union_left
      simp only [B0, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨heq, hp, hq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro pq hpq
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [Finset.mem_filter]
  have hbounds : pq.1 < nA ∧ pq.2 < nB := by
    rcases Finset.mem_union.mp hpq with h0 | h1
    · exact (Finset.mem_filter.mp h0).2
    · by_cases ht : t = 0
      · simp [B1, ht] at h1
      · simp only [B1, ht, ↓reduceIte, Finset.mem_filter] at h1
        exact h1.2
  constructor
  · rintro ⟨hvi, hdiv⟩
    have hv1 : v.1 / L = pq.1 := congrArg Prod.fst hdiv
    have hv2 : v.2 / L = pq.2 := congrArg Prod.snd hdiv
    exact ⟨⟨hvi, (Nat.div_lt_iff_lt_mul hL).mp (hv1 ▸ hbounds.1),
      (Nat.div_lt_iff_lt_mul hL).mp (hv2 ▸ hbounds.2)⟩, hdiv⟩
  · rintro ⟨⟨hvi, _, _⟩, hdiv⟩
    exact ⟨hvi, hdiv⟩

end M847f.BlockMul

end

-- ==================== m7e_large.lean ====================

/-!
Self-contained packed-word primitives, `17#` wheel discrepancy certificate lifted 5x to `37#`,
single-lane Abel summation for the large rough Linnik term, and block-chunked polynomial
convolution overflow certification (`Profile` + `exactSum` + `maxOK`).
-/

noncomputable section

namespace M847f.PackedRank
open M847f.Const

open Finset


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (_hb : 0 < b) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b ^ n) b]
    omega

private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b)
    (val : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) :
    (word b n f / b ^ i) % b = f i := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound b i f hb (fun j hj => val j (by omega))
  have v := val i hi
  have bp : 0 < b ^ i := Nat.pow_pos hb
  rw [eq, split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, split]
  simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one,
    pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]

def lane (w i x : ℕ) : ℕ := (x >>> (w * i)) % (2 ^ w)

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi

theorem eq_word_from_lanes {w n x : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) (f : ℕ → ℕ)
    (val : ∀ i < n, f i < 2 ^ w) (eq : ∀ i < n, lane w i x = f i) : x = word (2 ^ w) n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w * n
  · let i := j / w
    let k := j % w
    have hi : i < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
    have hk : k < w := Nat.mod_lt _ hw
    have decomp : w * i + k = j := Nat.div_add_mod j w
    have l := congrArg (fun z : ℕ => z.testBit k) ((eq i hi).trans (lane_word w n f val hi).symm)
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk, decide_true,
      Bool.true_and, decomp] using l
  · have p : 2 ^ (w * n) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have bound := word_bound _ _ f (Nat.two_pow_pos w) val
    rw [← pow_mul] at bound
    rw [Nat.testBit_lt_two_pow (hx.trans_le p), Nat.testBit_lt_two_pow (bound.trans_le p)]

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp [word, Finset.mul_sum, mul_assoc]

theorem word_mul_right (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp only [word, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem high_bit {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : w * n ≤ t) :
    (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f (Nat.two_pow_pos _) hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i

private theorem prefix_identity (f : ℕ → ℕ) (n b : ℕ) (hb : 1 ≤ b) :
    word b n (fun i => total f (i + 1)) * (b - 1) + word b n f = total f n * b ^ n := by
  have rad : b - 1 + 1 = b := by omega
  induction n with
  | zero => simp [word, total]
  | succ n ih =>
    have step (v : ℕ → ℕ) : word b (n + 1) v = word b n v + v n * b ^ n := Finset.sum_range_succ ..
    have ts : total f (n + 1) = total f n + f n := Finset.sum_range_succ ..
    rw [step, step, ts, pow_succ]
    calc
      _ = (word b n (fun i => total f (i + 1)) * (b - 1) + word b n f) +
          ((total f n + f n) * (b - 1) + f n) * b ^ n := by ring
      _ = (total f n + f n) * b ^ n * (b - 1 + 1) := by rw [ih]; ring
      _ = _ := by rw [rad, mul_assoc]

theorem prefixes (f : ℕ → ℕ) (n b : ℕ) (hb : 1 < b) :
    (total f n * b ^ n - word b n f) / (b - 1) = word b n (fun i => total f (i + 1)) := by
  rw [← prefix_identity f n b hb.le, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem ones (n b : ℕ) (hb : 1 < b) : (b ^ n - 1) / (b - 1) = word b n (fun _ => 1) := by
  have eq : word b n (fun _ => 1) * (b - 1) + 1 = b ^ n := by
    have rad : b - 1 + 1 = b := by omega
    induction n with
    | zero => simp [word]
    | succ n ih =>
      have next : word b (n + 1) (fun _ => 1) = word b n (fun _ => 1) + b ^ n := by
        simp [word, Finset.sum_range_succ]
      rw [next, pow_succ]
      calc
        _ = (word b n (fun _ => 1) * (b - 1) + 1) + b ^ n * (b - 1) := by ring
        _ = b ^ n * (b - 1 + 1) := by rw [ih]; ring
        _ = _ := by rw [rad]
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem indices (n b : ℕ) (hb : 1 < b) :
    (((n * b ^ n - (b ^ n - 1) / (b - 1)) / (b - 1)) - (b ^ n - 1) / (b - 1)) = word b n id := by
  rw [ones n b hb]
  have sum1 (i : ℕ) : total (fun _ => 1) i = i := by simp [total]
  have pre := prefixes (fun _ => 1) n b hb
  simp only [sum1] at pre
  rw [pre]
  apply Nat.sub_eq_of_eq_add
  simp only [word, id_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem word_mod (f : ℕ → ℕ) (n b : ℕ) (hb : 1 < b) :
    word b n f ≡ total f n [MOD b - 1] := by
  have h : (1 : ℕ) ≡ b [MOD b - 1] := (Nat.modEq_iff_dvd' hb.le).2 dvd_rfl
  induction n with
  | zero => simp [word, total, Nat.ModEq]
  | succ n ih =>
    change (∑ i ∈ range (n + 1), f i * b ^ i) ≡ (∑ i ∈ range (n + 1), f i) [MOD b - 1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add (by simpa using (Nat.ModEq.refl (f n)).mul (h.symm.pow n))

private theorem digit_bit {i n k : ℕ} (hi : i < n) (f : ℕ → ℕ)
    (hf : ∀ j < n, f j < 2 ^ (k + 1)) :
    (word (2 ^ (k + 1)) n f).testBit ((k + 1) * i + k) = (f i).testBit k := by
  have h := congrArg (fun w : ℕ => w.testBit k) (lane_word (k + 1) n f hf hi)
  simpa [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_comm] using h

theorem all_le (k n b : ℕ) (hb : b = 2 ^ (k + 1)) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ k) (hg : ∀ i < n, g i < 2 ^ k) :
    let guard := word b n (fun _ => 2 ^ k)
    ((guard + word b n g - word b n f) &&& guard) = guard → ∀ i < n, f i ≤ g i := by
  subst hb
  let b := 2 ^ (k + 1)
  intro guard checks i hi
  let diff := fun j => 2 ^ k + g j - f j
  have pos : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos _
  have gd : ∀ j < n, (2 : ℕ) ^ k < 2 ^ (k + 1) := by intro j _; rw [pow_succ]; omega
  have val : ∀ j < n, diff j < 2 ^ (k + 1) := by
    intro j hj
    dsimp [diff]
    rw [pow_succ]
    have := hg j hj
    omega
  have identify : guard + word b n g - word b n f = word b n diff := by
    apply Nat.sub_eq_of_eq_add
    change word b n (fun _ => 2 ^ k) + _ = _
    rw [word_add, word_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hv := hf j (Finset.mem_range.mp hj)
    have same : 2 ^ k + g j = diff j + f j := by dsimp [diff]; omega
    exact congrArg (fun x : ℕ => x * b ^ j) same
  have keep := congrArg (fun z : ℕ => z.testBit ((k + 1) * i + k)) checks
  rw [identify] at keep
  change ((word (2 ^ (k + 1)) n diff &&& word _ n (fun _ => 2 ^ k)).testBit _) =
    (word _ n (fun _ => 2 ^ k)).testBit _ at keep
  rw [Nat.testBit_and, digit_bit hi diff val, digit_bit hi _ gd] at keep
  have one : ((2 : ℕ) ^ k).testBit k = true := by simp
  rw [one] at keep
  have found : (diff i).testBit k = true := by simpa using keep
  have bound := Nat.ge_two_pow_of_testBit found
  dsimp [diff] at bound
  omega

/-- Self-contained doubling bit-repeater: repeats a `< 2 ^ step` seed `2 ^ k` times at stride `step`. -/
def repBit : ℕ → ℕ → ℕ → ℕ
  | 0, seed, _ => seed
  | k + 1, seed, step =>
      let prev := repBit k seed step
      prev ||| (prev <<< (step * 2 ^ k))

theorem repBit_lt (k seed step : ℕ) (hs : seed < 2 ^ step) :
    repBit k seed step < 2 ^ (step * 2 ^ k) := by
  induction k with
  | zero => simpa [repBit] using hs
  | succ k ih =>
    simp only [repBit]
    have hpow_le : step * 2 ^ k ≤ step * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left step (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k))
    have h1 : repBit k seed step < 2 ^ (step * 2 ^ (k + 1)) :=
      ih.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hpow_le)
    have h2 : (repBit k seed step <<< (step * 2 ^ k)) < 2 ^ (step * 2 ^ (k + 1)) := by
      rw [Nat.shiftLeft_eq, show step * 2 ^ (k + 1) = step * 2 ^ k + step * 2 ^ k by
        rw [pow_succ]; ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
    exact Nat.or_lt_two_pow h1 h2

theorem repBit_testBit (k seed step i : ℕ) (hstep : 0 < step) (hs : seed < 2 ^ step) :
    (repBit k seed step).testBit i = (decide (i / step < 2 ^ k) && seed.testBit (i % step)) := by
  induction k generalizing i with
  | zero =>
    simp only [repBit, pow_zero]
    by_cases h : i < step
    · have hd : i / step = 0 := Nat.div_eq_of_lt h
      have hm : i % step = i := Nat.mod_eq_of_lt h
      simp [hd, hm]
    · have hd : 1 ≤ i / step := (Nat.le_div_iff_mul_le hstep).mpr (by omega)
      have hlt : seed < 2 ^ i := hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp [Nat.testBit_lt_two_pow hlt, show ¬ i / step < 1 by omega]
  | succ k ih =>
    simp only [repBit, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    by_cases hi : i < step * 2 ^ k
    · have hdiv : i / step < 2 ^ k := (Nat.div_lt_iff_lt_mul hstep).mpr (by simpa [mul_comm] using hi)
      have hdiv2 : i / step < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have hnotle : ¬ step * 2 ^ k ≤ i := by omega
      simp [hdiv, hdiv2, hnotle]
    · have hge : step * 2 ^ k ≤ i := Nat.le_of_not_gt hi
      have hdiv_ge : 2 ^ k ≤ i / step := (Nat.le_div_iff_mul_le hstep).mpr (by simpa [mul_comm] using hge)
      have hsub_div : (i - step * 2 ^ k) / step = i / step - 2 ^ k := by
        have h1 : i = (i - step * 2 ^ k) + step * 2 ^ k := by omega
        have h2 : i / step = (i - step * 2 ^ k) / step + 2 ^ k := by
          conv_lhs => rw [h1, Nat.add_mul_div_left _ _ hstep]
        omega
      have hsub_mod : (i - step * 2 ^ k) % step = i % step := by
        have h1 : i = (i - step * 2 ^ k) + step * 2 ^ k := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
      have hnot : ¬ i / step < 2 ^ k := by omega
      have hiff : i / step - 2 ^ k < 2 ^ k ↔ i / step < 2 ^ (k + 1) := by rw [pow_succ]; omega
      simp [hge, hnot, hsub_div, hsub_mod, hiff]

end M847f.PackedRank

namespace M847f.Wheel17
open M847f.Const

open Finset M847f.PackedRank

def period : ℕ := 510510
def slope : ℕ := 92160
def hit (n : ℕ) : ℕ := if n.Coprime period then 1 else 0
def before (n : ℕ) : ℕ := total hit n

def mark (p k : ℕ) : ℕ := repBit k 1 (64 * p)

private theorem mark_spec {p k i j : ℕ} (hp : 0 < p) (cover : period ≤ p * 2 ^ k)
    (hi : i < period) (hj : j < 64) :
    (mark p k).testBit (64 * i + j) = true ↔ i % p = 0 ∧ j = 0 := by
  have h1 : 1 < 2 ^ (64 * p) := by
    have : 1 ≤ 64 * p := by omega
    exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
  rw [mark, repBit_testBit k 1 (64 * p) (64 * i + j) (by omega) h1]
  have rem := Nat.mod_lt i hp
  have hj' : 64 * (i % p) + j < 64 * p := by omega
  have ht := Nat.div_add_mod i p
  have eq : 64 * i + j = (64 * (i % p) + j) + (64 * p) * (i / p) := by
    nlinarith only [congrArg (fun y : ℕ => 64 * y) ht]
  have qlt : i / p < 2 ^ k := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hi.trans_le cover)
  rw [eq, Nat.add_mul_div_left _ _ (by omega : 0 < 64 * p), Nat.div_eq_of_lt hj', Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj', Bool.and_eq_true, decide_eq_true_iff,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨_, hz⟩; omega
  · rintro ⟨hmod, rfl⟩; exact ⟨qlt, by omega⟩

private def bad : ℕ :=
  mark 2 18 ||| mark 3 18 ||| mark 5 17 ||| mark 7 17 |||
  mark 11 16 ||| mark 13 16 ||| mark 17 15

private abbrev b : ℕ := 2 ^ 64
private def top (n : ℕ) : ℕ := (1 : ℕ) <<< (64 * n)
private theorem top_eq (n : ℕ) : top n = b ^ n := by rw [top, Nat.one_shiftLeft, pow_mul]

private def allSlots : ℕ := (top period - 1) / (b - 1)

private def mask : ℕ := (allSlots ^^^ (allSlots &&& bad)) % top period

private theorem exclude (i : ℕ) : i.Coprime period ↔
    i % 2 ≠ 0 ∧ i % 3 ≠ 0 ∧ i % 5 ≠ 0 ∧ i % 7 ≠ 0 ∧ i % 11 ≠ 0 ∧ i % 13 ≠ 0 ∧ i % 17 ≠ 0 := by
  have atp (p : ℕ) (hp : p.Prime) : i.Coprime p ↔ i % p ≠ 0 := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [show period = 2 * (3 * (5 * (7 * (11 * (13 * 17))))) by decide]
  simp only [Nat.coprime_mul_iff_right, atp 2 (by decide), atp 3 (by decide),
    atp 5 (by decide), atp 7 (by decide), atp 11 (by decide), atp 13 (by decide), atp 17 (by decide)]

private theorem allSlots_eq : allSlots = word b period (fun _ => 1) := by
  unfold allSlots
  rw [top_eq]
  exact ones period b (by decide)

private theorem allSlots_bit {i j : ℕ} (hi : i < period) (hj : j < 64) :
    allSlots.testBit (64 * i + j) = true ↔ j = 0 := by
  rw [allSlots_eq]
  have hv : ∀ r < period, (1 : ℕ) < 2 ^ 64 := fun _ _ => by decide
  have h := congrArg (fun z : ℕ => z.testBit j) (lane_word 64 period (fun _ => 1) hv hi)
  simp only [lane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
    Nat.testBit_shiftRight] at h
  rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem mask_word : mask = word b period hit := by
  have hv : ∀ i < period, hit i < 2 ^ 64 := by intro i _; unfold hit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < 64 * period
  · let i := t / 64
    let j := t % 64
    have hi : i < period := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).2 (by simpa [mul_comm] using small)
    have hj : j < 64 := Nat.mod_lt _ (by decide)
    have eq : 64 * i + j = t := Nat.div_add_mod t 64
    have h := congrArg (fun z : ℕ => z.testBit j) (lane_word 64 period hit hv hi)
    simp only [lane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
      Nat.testBit_shiftRight] at h
    rw [← eq]
    apply Bool.eq_iff_iff.mpr
    rw [h]
    have del (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ ¬ y = true := by
      cases x <;> cases y <;> decide
    have width : 64 * i + j < 64 * period := by omega
    have spec {p k : ℕ} (hp : 0 < p) (cov : period ≤ p * 2 ^ k) := mark_spec hp cov hi hj
    simp only [mask, top, bad, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, width, decide_true,
      Bool.true_and, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, del, Bool.or_eq_true,
      allSlots_bit hi hj,
      spec (p := 2) (k := 18) (by decide) (by decide),
      spec (p := 3) (k := 18) (by decide) (by decide),
      spec (p := 5) (k := 17) (by decide) (by decide),
      spec (p := 7) (k := 17) (by decide) (by decide),
      spec (p := 11) (k := 16) (by decide) (by decide),
      spec (p := 13) (k := 16) (by decide) (by decide),
      spec (p := 17) (k := 15) (by decide) (by decide)]
    by_cases hc : i.Coprime period
    · rw [hit, ite_eq_left hc, Nat.testBit_one_eq_true_iff_self_eq_zero]
      have hex := (exclude i).mp hc
      rcases eq_or_ne j 0 with hj0 | hj0
      · simp [hj0, hex]
      · simp [hj0]
    · rw [hit, ite_eq_right hc, Nat.zero_testBit]
      have hex : ¬ (i % 2 ≠ 0 ∧ i % 3 ≠ 0 ∧ i % 5 ≠ 0 ∧ i % 7 ≠ 0 ∧ i % 11 ≠ 0 ∧
          i % 13 ≠ 0 ∧ i % 17 ≠ 0) := fun h => hc ((exclude i).mpr h)
      rcases eq_or_ne j 0 with hj0 | hj0
      · simp only [hj0, true_and, Bool.false_eq_true, iff_false]
        intro h
        push Not at h
        exact hex ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · simp [hj0]
  · simp only [mask, top, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, small, decide_false, Bool.false_and]
    exact (high_bit hit hv (Nat.le_of_not_gt small)).symm

set_option maxRecDepth 8192 in
private def unitWord : ℕ := (top period - 1) / (b - 1)
set_option maxRecDepth 8192 in
private def indexWord : ℕ := (period * top period - unitWord) / (b - 1) - unitWord
set_option maxRecDepth 8192 in
private def counts : ℕ := (slope * top period - mask) / (b - 1)
set_option maxRecDepth 8192 in
private def guard : ℕ := unitWord * 2 ^ 63
set_option maxRecDepth 8192 in
private def testWord (l r : ℕ) : ℕ := (guard + r - l) &&& guard

-- Verify |before (r+1) - (92160/510510) * t| <= 544/100 = 136/25 for r <= t < r+1!
-- Equivalently: 25 * period * before (r+1) <= 25 * slope * r + 136 * period
--          and: 25 * slope * (r+1) <= 25 * period * before (r+1) + 136 * period.
set_option maxRecDepth 8192 in
private def certOK : Bool :=
  (mask % (b - 1) == slope) &&
  (testWord (25 * period * counts) (25 * slope * indexWord + 136 * period * unitWord) == guard) &&
  (testWord (25 * slope * (indexWord + unitWord)) (25 * period * counts + 136 * period * unitWord) == guard)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert_checked : certOK = true := by decide +kernel

private theorem total_le (n : ℕ) : before n ≤ n := by
  unfold before total
  calc
    ∑ i ∈ range n, hit i ≤ ∑ _i ∈ range n, 1 :=
      Finset.sum_le_sum (fun i _ => by unfold hit; split <;> decide)
    _ = n := by simp

private theorem periodic (n : ℕ) : before (period + n) = before period + before n := by
  have eq (j : ℕ) : hit (period + j) = hit j := by
    have gc : (period + j).Coprime period ↔ j.Coprime period := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm period j, Nat.gcd_add_self_left]
    simp only [hit, gc]
  unfold before total
  rw [Finset.sum_range_add]
  simp only [eq]

private theorem cycles (k r : ℕ) : before (k * period + r) = k * before period + before r := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ k ih =>
    have h1 : (k + 1) * period + r = period + (k * period + r) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * period) period, Nat.add_assoc]
    rw [h1, periodic, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm (k * before period) (before period), Nat.add_assoc]

noncomputable def wheelCount (w : ℕ) (t : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w)).card

private theorem count_eq (t : ℝ) : wheelCount period t = before (⌊t⌋₊ + 1) := by
  have eq : (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime period) =
      (Finset.range (⌊t⌋₊ + 1)).filter (fun n => n.Coprime period) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hn : n = 0
    · subst n; simp [period]
    · omega
  simp only [wheelCount, eq, Finset.card_filter, before, total, hit]

set_option maxRecDepth 8192 in
theorem bound_17 (t : ℝ) (ht : 0 ≤ t) :
    |(wheelCount period t : ℝ) - ((slope : ℝ) / period) * t| ≤ (136 : ℝ) / 25 := by
  have hc := cert_checked
  simp only [certOK, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hs, hl⟩, hr⟩ := hc
  have mmod : word b period hit % (b - 1) = total hit period % (b - 1) :=
    word_mod hit period b (by decide)
  rw [← mask_word, hs] at mmod
  have hbp : before period < b - 1 := lt_of_le_of_lt (total_le period) (by decide)
  have htot : total hit period = before period := rfl
  rw [htot, Nat.mod_eq_of_lt hbp] at mmod
  have hu : unitWord = word b period (fun _ => 1) := by
    unfold unitWord; rw [top_eq]; exact ones period b (by decide)
  have hiw : indexWord = word b period id := by
    unfold indexWord unitWord; rw [top_eq]; exact indices period b (by decide)
  have hrank : counts = word b period (fun i => before (i + 1)) := by
    unfold counts; rw [top_eq, mmod, ← htot, mask_word]; exact prefixes hit period b (by decide)
  have hgw : guard = word b period (fun _ => 2 ^ 63) := by
    unfold guard; rw [mul_comm, hu, word_mul_left]; simp
  have wf : 25 * period * counts = word b period (fun j => 25 * period * before (j + 1)) := by
    rw [hrank, word_mul_left]
  have wg : 25 * slope * indexWord + 136 * period * unitWord =
      word b period (fun j => 25 * slope * id j + 136 * period * 1) := by
    rw [hiw, hu, word_mul_left, word_mul_left, word_add]
  have wf' : 25 * slope * (indexWord + unitWord) =
      word b period (fun j => 25 * slope * (id j + 1)) := by
    rw [hiw, hu, word_add, word_mul_left]
  have wg' : 25 * period * counts + 136 * period * unitWord =
      word b period (fun j => 25 * period * before (j + 1) + 136 * period * 1) := by
    rw [wf, hu, word_mul_left, word_add]
  unfold testWord at hl hr
  rw [wf, wg, hgw] at hl
  rw [wf', wg', hgw] at hr
  have ba (j : ℕ) (hj : j < period) : before (j + 1) ≤ 510510 :=
    (total_le _).trans (by change j < 510510 at hj; omega)
  have vb1 (j : ℕ) (hj : j < period) : 25 * period * before (j + 1) < 2 ^ 63 := by
    have := ba j hj; dsimp [period]; omega
  have vb2 (j : ℕ) (hj : j < period) : 25 * slope * id j + 136 * period * 1 < 2 ^ 63 := by
    change j < 510510 at hj; dsimp [period, slope]; omega
  have vb3 (j : ℕ) (hj : j < period) : 25 * slope * (id j + 1) < 2 ^ 63 := by
    change j < 510510 at hj; dsimp [slope]; omega
  have vb4 (j : ℕ) (hj : j < period) : 25 * period * before (j + 1) + 136 * period * 1 < 2 ^ 63 := by
    have := ba j hj; dsimp [period]; omega
  let m := ⌊t⌋₊
  let k := m / period
  let r := m % period
  have hm : k * period + r = m := Nat.div_add_mod' m period
  have hrlt : r < period := Nat.mod_lt _ (by decide)
  have low := all_le 63 period b rfl (fun j => 25 * period * before (j + 1))
    (fun j => 25 * slope * id j + 136 * period * 1) vb1 vb2 hl r hrlt
  have high := all_le 63 period b rfl (fun j => 25 * slope * (id j + 1))
    (fun j => 25 * period * before (j + 1) + 136 * period * 1) vb3 vb4 hr r hrlt
  have he : before (m + 1) = k * slope + before (r + 1) := by
    rw [← hm, Nat.add_assoc, cycles, ← mmod]
  have b1_nat : 25 * period * before (m + 1) ≤ 25 * slope * m + 136 * period := by
    rw [he, ← hm]; dsimp [id] at low; nlinarith only [low]
  have b2_nat : 25 * slope * (m + 1) ≤ 25 * period * before (m + 1) + 136 * period := by
    rw [he, ← hm]; dsimp [id] at high; nlinarith only [high]
  have b1 : (25 : ℝ) * (period : ℝ) * (before (m + 1) : ℝ) ≤ 25 * (slope : ℝ) * m + 136 * period := by
    exact_mod_cast b1_nat
  have b2 : (25 : ℝ) * (slope : ℝ) * ((m : ℝ) + 1) ≤ 25 * (period : ℝ) * (before (m + 1) : ℝ) + 136 * period := by
    exact_mod_cast b2_nat
  have tm : (m : ℝ) ≤ t := Nat.floor_le ht
  have mt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hper : (0 : ℝ) < period := by norm_num [period]
  have hsl : (0 : ℝ) ≤ slope := by norm_num [slope]
  rw [count_eq]
  apply abs_le.mpr
  constructor
  · have hstep : (25 : ℝ) * (slope : ℝ) * t ≤ 25 * (period : ℝ) * (before (m + 1) : ℝ) + 136 * period := by
      nlinarith only [b2, mt, hsl]
    have hdiv : ((slope : ℝ) / period) * t - (136 : ℝ) / 25 ≤ (before (m + 1) : ℝ) := by
      rw [sub_le_iff_le_add]
      have : (25 : ℝ) * (period : ℝ) * (((slope : ℝ) / period) * t) ≤
          (25 : ℝ) * (period : ℝ) * ((before (m + 1) : ℝ) + 136 / 25) := by
        have e1 : (25 : ℝ) * (period : ℝ) * (((slope : ℝ) / period) * t) = 25 * (slope : ℝ) * t := by
          field_simp [hper.ne']
        have e2 : (25 : ℝ) * (period : ℝ) * ((before (m + 1) : ℝ) + 136 / 25) =
            25 * (period : ℝ) * (before (m + 1) : ℝ) + 136 * period := by ring
        linarith only [hstep, e1, e2]
      nlinarith only [this, hper]
    linarith only [hdiv]
  · have hstep : (25 : ℝ) * (period : ℝ) * (before (m + 1) : ℝ) ≤ 25 * (slope : ℝ) * t + 136 * period := by
      nlinarith only [b1, tm, hsl]
    have : (25 : ℝ) * (period : ℝ) * ((before (m + 1) : ℝ) - ((slope : ℝ) / period) * t) ≤
        (25 : ℝ) * (period : ℝ) * (136 / 25) := by
      have e1 : (25 : ℝ) * (period : ℝ) * ((before (m + 1) : ℝ) - ((slope : ℝ) / period) * t) =
          25 * (period : ℝ) * (before (m + 1) : ℝ) - 25 * (slope : ℝ) * t := by
        field_simp [hper.ne']
      linarith only [hstep, e1]
    nlinarith only [this, hper]

end M847f.Wheel17

namespace M847f.WheelLift
open M847f.Const

open Finset M847f.Wheel17

private noncomputable def points (w : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w)

private theorem mem_points {w n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points w t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  constructor
  · rintro ⟨⟨hl, hu⟩, hc⟩; exact ⟨hl, hu, hc⟩
  · rintro ⟨hl, hu, hc⟩; exact ⟨⟨hl, hu⟩, hc⟩

theorem split {w p : ℕ} (hp : p.Prime) (hc : p.Coprime w) {t : ℝ} (ht : 0 ≤ t) :
    wheelCount w t = wheelCount (w * p) t + wheelCount w (t / p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points w t).filter (fun n => ¬ p ∣ n) = points (w * p) t := by
    ext n
    simp only [mem_filter, mem_points ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬ p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p * m ∈ points w t ↔ m ∈ points w (t / p) := by
    rw [mem_points ht, mem_points ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m : ℝ) (p : ℝ)]
    simp [hp.pos]
    tauto
  have removed : (points w (t / p)).card = ((points w t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn; obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn; exact ⟨m, (product m).mp hn, rfl⟩
  change (points w t).card = (points (w * p) t).card + (points w (t / p)).card
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

def ErrorBound (w : ℕ) (density err : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → |(wheelCount w t : ℝ) - density * t| ≤ err

theorem lift {w p : ℕ} {density err : ℝ} (hp : p.Prime) (hc : p.Coprime w)
    (bound : ErrorBound w density err) :
    ErrorBound (w * p) (density * (1 - 1 / (p : ℝ))) (2 * err) := by
  intro t ht
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have lhs := abs_le.mp (bound t ht)
  have rhs := abs_le.mp (bound (t / p) (div_nonneg ht pp.le))
  have eq : (wheelCount w t : ℝ) = (wheelCount (w * p) t : ℝ) + (wheelCount w (t / p) : ℝ) := by
    exact_mod_cast split hp hc ht
  have den : density * (1 - 1 / (p : ℝ)) * t = density * t - density * (t / p) := by ring
  rw [den]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩


theorem wheel47_error : ErrorBound 614889782588491410 alpha47 err47 := by
  have h17 : ErrorBound 510510 ((92160 : ℝ) / 510510) ((136 : ℝ) / 25) := bound_17
  have h19 := lift (p := 19) (by decide) (by decide) h17
  have h23 := lift (p := 23) (by decide) (by decide) h19
  have h29 := lift (p := 29) (by decide) (by decide) h23
  have h31 := lift (p := 31) (by decide) (by decide) h29
  have h37 := lift (p := 37) (by decide) (by decide) h31
  have h41 := lift (p := 41) (by decide) (by decide) h37
  have h43 := lift (p := 43) (by decide) (by decide) h41
  have h47 := lift (p := 47) (by decide) (by decide) h43
  convert h47 using 1 <;> norm_num [alpha47, err47]

end M847f.WheelLift

end


-- ==================== m847f_rough_mobius.lean ====================

noncomputable section

namespace M847f.RoughMobius
open M847f.Const ArithmeticFunction

def smallRoughPrimes : List ℕ := [53, 59, 61, 67, 71, 73, 79, 83]

def roughMu (d : ℕ) : ℤ :=
  if d = 0 ∨ ¬ d.Coprime wheel then 0
  else if d = 1 then 1
  else match smallRoughPrimes.find? (fun p => decide (p ∣ d)) with
    | none => -1
    | some p =>
      if d = p then -1
      else if p * p ∣ d then 0
      else 1

private theorem small_prime_cases :
    ∀ m : Fin 89, m.val.Prime → m.val ∣ wheel ∨ m.val ∈ smallRoughPrimes := by
  decide +kernel

private theorem smallRoughPrimes_prime : ∀ p ∈ smallRoughPrimes, p.Prime := by
  have h : smallRoughPrimes.all (fun p => decide p.Prime) = true := by decide +kernel
  intro p hp; exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem smallRoughPrimes_ge53 : ∀ p ∈ smallRoughPrimes, 53 ≤ p := by
  have h : smallRoughPrimes.all (fun p => decide (53 ≤ p)) = true := by decide +kernel
  intro p hp; exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem prime_lt_53_dvd_wheel : ∀ p : Fin 53, p.val.Prime → p.val ∣ wheel := by
  decide +kernel

private theorem coprime_wheel_minFac_ge53 {n : ℕ} (hn : 1 < n) (hc : n.Coprime wheel) :
    53 ≤ n.minFac := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  by_contra hlt
  have hdvdw : n.minFac ∣ wheel := prime_lt_53_dvd_wheel ⟨n.minFac, by omega⟩ hp
  have hdvdg : n.minFac ∣ Nat.gcd n wheel := Nat.dvd_gcd (Nat.minFac_dvd n) hdvdw
  rw [hc.gcd_eq_one] at hdvdg
  exact hp.not_dvd_one hdvdg

theorem roughMu_eq {d : ℕ} (hd : d ≤ Dmax) :
    roughMu d = if d.Coprime wheel then (ArithmeticFunction.moebius d : ℤ) else 0 := by
  unfold roughMu
  by_cases h0 : d = 0
  · subst h0; simp
  by_cases hc : d.Coprime wheel
  · have hnc : ¬ (d = 0 ∨ ¬ d.Coprime wheel) := fun h => h.elim h0 (fun h' => h' hc)
    rw [ite_eq_right hnc, ite_eq_left hc]
    by_cases h1 : d = 1
    · subst h1; simp
    rw [ite_eq_right h1]
    have hd1 : 1 < d := by omega
    cases hfind : smallRoughPrimes.find? (fun p => decide (p ∣ d)) with
    | none =>
      have hnone : ∀ p ∈ smallRoughPrimes, ¬ (p ∣ d) := by
        intro p hp hdvd
        have hfalse := List.find?_eq_none.mp hfind p hp
        simp [hdvd] at hfalse
      have hprime : d.Prime := by
        by_contra hnp
        have hmf : d.minFac.Prime := Nat.minFac_prime (by omega)
        have hsq : d.minFac ^ 2 ≤ d := Nat.minFac_sq_le_self (by omega) hnp
        have hlt89 : d.minFac < 89 := by dsimp [Dmax] at hd; nlinarith
        rcases small_prime_cases ⟨d.minFac, hlt89⟩ hmf with hdw | hmem
        · have hdvdg : d.minFac ∣ Nat.gcd d wheel := Nat.dvd_gcd (Nat.minFac_dvd d) hdw
          rw [hc.gcd_eq_one] at hdvdg
          exact hmf.not_dvd_one hdvdg
        · exact hnone d.minFac hmem (Nat.minFac_dvd d)
      exact (ArithmeticFunction.moebius_apply_prime hprime).symm
    | some p =>
      dsimp only
      have hmem : p ∈ smallRoughPrimes := List.mem_of_find?_eq_some hfind
      have hpdvd : p ∣ d := of_decide_eq_true (List.find?_some (p := fun q => decide (q ∣ d)) hfind)
      have hp : p.Prime := smallRoughPrimes_prime p hmem
      have hp53 : 53 ≤ p := smallRoughPrimes_ge53 p hmem
      by_cases hdp : d = p
      · rw [ite_eq_left hdp]; subst hdp
        exact (ArithmeticFunction.moebius_apply_prime hp).symm
      rw [ite_eq_right hdp]
      by_cases hsq : p * p ∣ d
      · rw [ite_eq_left hsq]
        have hnsq : ¬ Squarefree d := by
          intro hsf
          exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
        exact (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq).symm
      rw [ite_eq_right hsq]
      obtain ⟨q, hqeq⟩ := hpdvd
      have hq_pos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this; simp at hqeq; omega
      have hq_gt1 : 1 < q := by
        by_contra hq1
        have : q = 1 := by omega
        subst this; simp at hqeq; exact hdp hqeq
      have hqc : q.Coprime wheel := (Nat.coprime_mul_iff_left.mp (hqeq ▸ hc)).2
      have hq_lt : q < 2809 := by dsimp [Dmax] at hd; nlinarith
      have hq_prime : q.Prime := by
        by_contra hnp
        have hm := coprime_wheel_minFac_ge53 hq_gt1 hqc
        have hmsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
        nlinarith
      have hpq_ne : p ≠ q := by
        intro heq; subst heq; exact hsq (hqeq ▸ dvd_refl _)
      have hcop_pq : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun hdvd =>
        hpq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hdvd)
      rw [hqeq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq,
        ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq_prime]
      norm_num
  · have hor : d = 0 ∨ ¬ d.Coprime wheel := Or.inr hc
    rw [ite_eq_left hor, ite_eq_right hc]

end M847f.RoughMobius

end

noncomputable section

namespace M847f.RoundedLog
open M847f.Const

open Finset

def Q64 : ℕ := 2 ^ 64

/-- `atanhLoop p q k j u acc` sums `k` terms of `2 * Q64 * (p/q)^(2*j+1) / (2*j+1)`. -/
def atanhLoop (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, j, u, acc =>
      let acc' := acc + u / (2 * j + 1)
      let u' := (u * p * p) / (q * q)
      atanhLoop p q k (j + 1) u' acc'

def atanh64 (p q : ℕ) : ℕ :=
  if q = 0 then 0 else atanhLoop p q 18 0 ((2 * Q64 * p) / q) 0

def log2Lo56 : ℕ := atanh64 1 3 >>> 8
def log2Hi56 : ℕ := ((atanh64 1 3 + 40) >>> 8) + 1

/-- Lower and upper 56-bit bounds for `Q56 * Real.log n` (for `n ≥ 1`). -/
def logNatBounds56 (n : ℕ) : ℕ × ℕ :=
  if n ≤ 1 then (0, 0)
  else
    let k := Nat.log 2 n
    let pow2 := (1 : ℕ) <<< k
    let p := n - pow2
    let q := n + pow2
    let s := atanh64 p q
    (k * log2Lo56 + (s >>> 8), k * log2Hi56 + ((s + 40) >>> 8) + 1)

private theorem hasDerivAt_log_atanh {t : ℝ} (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have ha : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun x => 1 - x) (-1) t := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
  have hq : HasDerivAt (fun x => (1 + x) / (1 - x)) ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    ha.div hb h2.ne'
  have hl := hq.log (div_pos h1 h2).ne'
  have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith
  convert hl using 1
  field_simp [h1.ne', h2.ne', h12]
  ring

private theorem hasDerivAt_poly_atanh (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => 2 * ∑ j ∈ range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (2 * ∑ j ∈ range N, t ^ (2 * j)) t := by
  have hs : HasDerivAt (fun x => ∑ j ∈ range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (∑ j ∈ range N, t ^ (2 * j)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp := (hasDerivAt_pow (2 * j + 1) t).div_const ((2 * j + 1 : ℕ) : ℝ)
    have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert hp using 1
    push_cast
    field_simp [hne]
  exact hs.const_mul 2

private theorem atanh_deriv_lower (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
    2 * (∑ j ∈ range N, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + y) / (1 - y)) := by
  let f : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * ∑ j ∈ range N, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hdf : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (2 / (1 - t ^ 2) - 2 * ∑ j ∈ range N, t ^ (2 * j)) t := fun t ht =>
    (hasDerivAt_log_atanh (by linarith [ht.1]) (by linarith [ht.2])).sub (hasDerivAt_poly_atanh N t)
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun t ht => (hdf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hdf t ht').deriv]
      have hgeom : (∑ j ∈ range N, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
        have h := geom_sum_mul (t ^ 2) N; linarith
      have hpow : ∀ j, t ^ (2 * j) = (t ^ 2) ^ j := fun j => pow_mul t 2 j
      simp_rw [hpow]
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hnonneg : 0 ≤ (t ^ 2) ^ N := by positivity
      rw [sub_nonneg, ← mul_le_mul_iff_left₀ hpos]
      have hcancel : 2 / (1 - t ^ 2) * (1 - t ^ 2) = 2 := div_mul_cancel₀ 2 hpos.ne'
      nlinarith [hgeom, hcancel, hnonneg]
  have hge := hmono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 3) by norm_num) ⟨hy0, hy1⟩ hy0
  rw [hf0] at hge
  dsimp [f] at hge
  linarith

private theorem atanh_deriv_upper (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
    Real.log ((1 + y) / (1 - y)) ≤
      2 * (∑ j ∈ range N, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
        (9 / 4 : ℝ) * y ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) := by
  let g : ℝ → ℝ := fun t =>
    2 * (∑ j ∈ range N, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
      (9 / 4 : ℝ) * t ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) -
      Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  have hd3 (t : ℝ) : HasDerivAt (fun x => (9 / 4 : ℝ) * x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
      ((9 / 4 : ℝ) * t ^ (2 * N)) t := by
    have hp := ((hasDerivAt_pow (2 * N + 1) t).const_mul (9 / 4 : ℝ)).div_const ((2 * N + 1 : ℕ) : ℝ)
    have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert hp using 1
    push_cast
    field_simp [hne]
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt g (2 * ∑ j ∈ range N, t ^ (2 * j) + (9 / 4 : ℝ) * t ^ (2 * N) - 2 / (1 - t ^ 2)) t :=
    fun t ht => ((hasDerivAt_poly_atanh N t).add (hd3 t)).sub
      (hasDerivAt_log_atanh (by linarith [ht.1]) (by linarith [ht.2]))
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun t ht => (hdg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hdg t ht').deriv]
      have hgeom : (∑ j ∈ range N, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
        have h := geom_sum_mul (t ^ 2) N; linarith
      have hpow : ∀ j, t ^ (2 * j) = (t ^ 2) ^ j := fun j => pow_mul t 2 j
      simp_rw [hpow]
      have hge89 : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hpos : 0 < 1 - t ^ 2 := by linarith
      have htnn : 0 ≤ (t ^ 2) ^ N := by positivity
      rw [sub_nonneg, ← mul_le_mul_iff_left₀ hpos]
      have hcancel : 2 / (1 - t ^ 2) * (1 - t ^ 2) = 2 := div_mul_cancel₀ 2 hpos.ne'
      nlinarith [hgeom, hcancel, hge89, htnn]
  have hge := hmono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 3) by norm_num) ⟨hy0, hy1⟩ hy0
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

private theorem nat_div_lower {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) (b := b) hb
    linarith
  have hltR : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
  exact hltR

private theorem atanhLoop_bounds {p q : ℕ} (hq : 0 < q) (h3p : 3 * p ≤ q) :
    ∀ (k j u acc : ℕ),
      let y : ℝ := (p : ℝ) / (q : ℝ)
      (2 * (Q64 : ℝ) * y ^ (2 * j + 1) - ((j + 1 : ℕ) : ℝ) ≤ (u : ℝ)) →
      ((u : ℝ) ≤ 2 * (Q64 : ℝ) * y ^ (2 * j + 1)) →
      ((acc : ℝ) + (2 * (Q64 : ℝ) * ∑ r ∈ range k, y ^ (2 * (j + r) + 1) / ((2 * (j + r) + 1 : ℕ) : ℝ))
          - 2 * (k : ℝ) ≤ (atanhLoop p q k j u acc : ℝ)) ∧
      ((atanhLoop p q k j u acc : ℝ) ≤
        (acc : ℝ) + 2 * (Q64 : ℝ) * ∑ r ∈ range k, y ^ (2 * (j + r) + 1) / ((2 * (j + r) + 1 : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro j u acc _ _ _
    simp [atanhLoop]
  | succ k ih =>
    intro j u acc y hlo hhi
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 / 3 := by
      dsimp [y]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show p * 3 ≤ 1 * q by omega)
    let u' := (u * p * p) / (q * q)
    have hy2 : ((u * p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) = (u : ℝ) * y ^ 2 := by
      dsimp [y]; push_cast; ring
    have hpow : y ^ (2 * (j + 1) + 1) = y ^ (2 * j + 1) * y ^ 2 := by ring
    have hy2nn : 0 ≤ y ^ 2 := by positivity
    have hu'_hi : (u' : ℝ) ≤ 2 * (Q64 : ℝ) * y ^ (2 * (j + 1) + 1) := by
      have hdiv : (u' : ℝ) ≤ ((u * p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
        dsimp [u']; exact Nat.cast_div_le
      rw [hpow]
      nlinarith [hdiv, hy2, hhi, hy2nn]
    have hu'_lo : 2 * (Q64 : ℝ) * y ^ (2 * (j + 1) + 1) - ((j + 2 : ℕ) : ℝ) ≤ (u' : ℝ) := by
      have hdiv : ((u * p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) - 1 < (u' : ℝ) :=
        nat_div_lower (by positivity)
      have hy2le : y ^ 2 ≤ 1 := by nlinarith
      have hj1 : ((j + 1 : ℕ) : ℝ) * y ^ 2 ≤ ((j + 1 : ℕ) : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by positivity]
      have hj2 : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hpow, hj2]
      nlinarith [hdiv, hy2, hlo, hy2nn, hj1]
    have hrec := ih (j + 1) u' (acc + u / (2 * j + 1)) hu'_lo hu'_hi
    have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hterm_hi : ((u / (2 * j + 1) : ℕ) : ℝ) ≤ 2 * (Q64 : ℝ) * y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) :=
      (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hhi hpos.le)
    have hterm_lo : 2 * (Q64 : ℝ) * y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) - 2 ≤
        ((u / (2 * j + 1) : ℕ) : ℝ) := by
      have hd : (u : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 < ((u / (2 * j + 1) : ℕ) : ℝ) :=
        nat_div_lower (by omega)
      have hfrac : ((j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hpos]
        exact_mod_cast (show j + 1 ≤ 2 * j + 1 by omega)
      have hdivlo := div_le_div_of_nonneg_right hlo hpos.le
      rw [sub_div] at hdivlo
      linarith
    have hsum :
        (∑ r ∈ range (k + 1), y ^ (2 * (j + r) + 1) / ((2 * (j + r) + 1 : ℕ) : ℝ)) =
        y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) +
          ∑ r ∈ range k, y ^ (2 * (j + 1 + r) + 1) / ((2 * (j + 1 + r) + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have heq : j + (r + 1) = j + 1 + r := by omega
      rw [heq]
    simp only [atanhLoop]
    change _ ∧ _
    have hacc : ((acc + u / (2 * j + 1) : ℕ) : ℝ) = (acc : ℝ) + ((u / (2 * j + 1) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hacc] at hrec
    change ((acc : ℝ) + ((u / (2 * j + 1) : ℕ) : ℝ) +
        2 * (Q64 : ℝ) * ∑ r ∈ range k, y ^ (2 * (j + 1 + r) + 1) / ((2 * (j + 1 + r) + 1 : ℕ) : ℝ) -
        2 * (k : ℝ) ≤ _) ∧
      (_ ≤ (acc : ℝ) + ((u / (2 * j + 1) : ℕ) : ℝ) +
        2 * (Q64 : ℝ) * ∑ r ∈ range k, y ^ (2 * (j + 1 + r) + 1) / ((2 * (j + 1 + r) + 1 : ℕ) : ℝ)) at hrec
    rw [hsum, mul_add, ← mul_div_assoc]
    dsimp only [u'] at hrec
    constructor
    · have hk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk]
      linarith [hrec.1, hterm_lo]
    · linarith [hrec.2, hterm_hi]

theorem atanh64_bounds {p q : ℕ} (hq : 0 < q) (h3p : 3 * p ≤ q) :
    let y : ℝ := (p : ℝ) / (q : ℝ)
    (atanh64 p q : ℝ) ≤ (Q64 : ℝ) * Real.log ((1 + y) / (1 - y)) ∧
    (Q64 : ℝ) * Real.log ((1 + y) / (1 - y)) ≤ (atanh64 p q : ℝ) + 40 := by
  intro y
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 / 3 := by
    dsimp [y]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show p * 3 ≤ 1 * q by omega)
  have hu0_hi : (((2 * Q64 * p) / q : ℕ) : ℝ) ≤ 2 * (Q64 : ℝ) * y ^ (2 * 0 + 1) := by
    have hd : (((2 * Q64 * p) / q : ℕ) : ℝ) ≤ ((2 * Q64 * p : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
    have heq : ((2 * Q64 * p : ℕ) : ℝ) / (q : ℝ) = 2 * (Q64 : ℝ) * y ^ (2 * 0 + 1) := by
      dsimp [y]; push_cast; ring
    linarith
  have hu0_lo : 2 * (Q64 : ℝ) * y ^ (2 * 0 + 1) - ((0 + 1 : ℕ) : ℝ) ≤ (((2 * Q64 * p) / q : ℕ) : ℝ) := by
    have hd := nat_div_lower (a := 2 * Q64 * p) hq
    have heq : ((2 * Q64 * p : ℕ) : ℝ) / (q : ℝ) = 2 * (Q64 : ℝ) * y ^ (2 * 0 + 1) := by
      dsimp [y]; push_cast; ring
    push_cast
    linarith
  have hloop := atanhLoop_bounds hq h3p 18 0 ((2 * Q64 * p) / q) 0 hu0_lo hu0_hi
  simp only [Nat.cast_zero, zero_add] at hloop
  have hlow := atanh_deriv_lower 18 hy0 hy1
  have hupp := atanh_deriv_upper 18 hy0 hy1
  have hQpos : (0 : ℝ) ≤ (Q64 : ℝ) := by positivity
  have htail : (Q64 : ℝ) * ((9 / 4 : ℝ) * y ^ 37 / 37) ≤ 4 := by
    have hy37 : y ^ 37 ≤ (1 / 3 : ℝ) ^ 37 := pow_le_pow_left₀ hy0 hy1 37
    have hnum : (Q64 : ℝ) * ((9 / 4 : ℝ) * (1 / 3 : ℝ) ^ 37 / 37) ≤ 4 := by
      norm_num [Q64]
    have hmono : (Q64 : ℝ) * ((9 / 4 : ℝ) * y ^ 37 / 37) ≤
        (Q64 : ℝ) * ((9 / 4 : ℝ) * (1 / 3 : ℝ) ^ 37 / 37) := by
      nlinarith [hy37, hQpos]
    linarith
  have hqne : q ≠ 0 := by omega
  simp only [atanh64, hqne, ↓reduceIte]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlow hQpos
    linarith [hloop.2, hmul]
  · have hmul := mul_le_mul_of_nonneg_left hupp hQpos
    norm_num at hmul hloop
    linarith [hloop.1, hmul, htail]

private theorem shift8_bounds (s : ℕ) (x : ℝ) (hlo : (s : ℝ) ≤ (Q64 : ℝ) * x)
    (hhi : (Q64 : ℝ) * x ≤ (s : ℝ) + 40) :
    ((s >>> 8 : ℕ) : ℝ) ≤ (Q56 : ℝ) * x ∧
    (Q56 : ℝ) * x ≤ ((((s + 40) >>> 8) + 1 : ℕ) : ℝ) := by
  have hQ : (Q64 : ℝ) = 256 * (Q56 : ℝ) := by norm_num [Q64, Q56]
  have hs1 : ((s >>> 8 : ℕ) : ℝ) ≤ (s : ℝ) / 256 := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast (Nat.cast_div_le (m := s) (n := 256) (α := ℝ))
  have hs2 : ((s + 40 : ℕ) : ℝ) / 256 < ((((s + 40) >>> 8) + 1 : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]
    have h := nat_div_lower (a := s + 40) (b := 256) (by decide)
    push_cast at h ⊢
    linarith
  rw [hQ] at hlo hhi
  constructor
  · linarith [hlo, hs1]
  · push_cast at hs2 ⊢
    linarith [hhi, hs2]

theorem log2_bounds56 :
    (log2Lo56 : ℝ) ≤ (Q56 : ℝ) * Real.log 2 ∧ (Q56 : ℝ) * Real.log 2 ≤ (log2Hi56 : ℝ) := by
  have h := atanh64_bounds (p := 1) (q := 3) (by decide) (by decide)
  dsimp only at h
  have h2 : ((1 + ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) / (1 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = 2 := by norm_num
  rw [h2] at h
  exact shift8_bounds (atanh64 1 3) (Real.log 2) h.1 h.2

theorem logNatBounds56_spec {n : ℕ} (hn : 1 ≤ n) :
    ((logNatBounds56 n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
    (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logNatBounds56 n).2 : ℝ) := by
  unfold logNatBounds56
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp
  simp only [h1, ↓reduceIte]
  let k := Nat.log 2 n
  let pow2 := (1 : ℕ) <<< k
  let p := n - pow2
  let q := n + pow2
  have hpow2 : pow2 = 2 ^ k := by dsimp [pow2]; rw [Nat.one_shiftLeft]
  have hle : pow2 ≤ n := hpow2 ▸ Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * pow2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ, mul_comm] at h
    simpa [k, hpow2] using h
  have hpos_pow2 : 0 < pow2 := hpow2 ▸ Nat.two_pow_pos k
  have hqpos : 0 < q := by dsimp [q]; omega
  have h3p : 3 * p ≤ q := by dsimp [p, q]; omega
  have ha := atanh64_bounds hqpos h3p
  dsimp only at ha
  have hrat : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) = (n : ℝ) / (pow2 : ℝ) := by
    have hqR : (q : ℝ) ≠ 0 := by positivity
    have hpR : (p : ℝ) = (n : ℝ) - (pow2 : ℝ) := by dsimp [p]; exact Nat.cast_sub hle
    have hqR' : (q : ℝ) = (n : ℝ) + (pow2 : ℝ) := by dsimp [q]; push_cast; rfl
    have hpow2R : (pow2 : ℝ) ≠ 0 := by positivity
    have hqsub : (q : ℝ) - (p : ℝ) = 2 * (pow2 : ℝ) := by rw [hpR, hqR']; ring
    have hqadd : (q : ℝ) + (p : ℝ) = 2 * (n : ℝ) := by rw [hpR, hqR']; ring
    have h1 : 1 + (p : ℝ) / (q : ℝ) = ((q : ℝ) + (p : ℝ)) / (q : ℝ) := by field_simp [hqR]
    have h2 : 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by field_simp [hqR]
    rw [h1, h2, div_div_div_cancel_right₀ hqR, hqadd, hqsub]
    field_simp [hpow2R]
  rw [hrat] at ha
  have hs := shift8_bounds (atanh64 p q) (Real.log ((n : ℝ) / (pow2 : ℝ))) ha.1 ha.2
  have hlog_eq : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (pow2 : ℝ)) := by
    have hnR : (0 : ℝ) < n := by positivity
    have hpR : (0 : ℝ) < pow2 := by positivity
    rw [Real.log_div hnR.ne' hpR.ne', hpow2, Nat.cast_pow, Real.log_pow]
    ring
  have hl2 := log2_bounds56
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  rw [hlog_eq, mul_add]
  push_cast
  push_cast at hs
  constructor
  · nlinarith [hl2.1, hs.1, hk0]
  · nlinarith [hl2.2, hs.2, hk0]

end M847f.RoundedLog

end

-- ==================== m7e_large_grouped.lean ====================

noncomputable section

namespace M847f.LargeGrouped
open M847f.Const

open Finset ArithmeticFunction


abbrev AF := ArithmeticFunction ℝ

def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

def largeFactors (f : AF) (B0 : ℕ) : AF :=
  ⟨fun n => if B0 < n then f n else 0, by simp⟩

def D (f : AF) : AF :=
  ⟨fun n => f n * Real.log n, by simp⟩

def wheelCount (w : ℕ) (t : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w)).card

def abelCount (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

def H_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (roughMu d : ℝ) / (d : ℝ)
def M_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (roughMu d : ℝ)
def L_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (roughMu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))
def A_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, |(roughMu d : ℝ)|
def AL_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, |(roughMu d : ℝ)| * Real.log (d : ℝ)

private theorem abelCount_eq_wheelCount (t : ℝ) :
    abelCount (fun k => if 0 < k ∧ k.Coprime wheel then (1 : ℝ) else 0) t = (wheelCount wheel t : ℝ) := by
  unfold abelCount wheelCount
  rw [Finset.card_filter, Nat.cast_sum]
  have hsplit : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [hk1]

private theorem mul_bound_of_abs {a b m e : ℝ} (h : |b - m| ≤ e) :
    a * b ≤ a * m + |a| * e := by
  have h1 : a * b - a * m = a * (b - m) := by ring
  have h2 : a * (b - m) ≤ |a * (b - m)| := le_abs_self _
  rw [abs_mul] at h2
  have h3 : |a| * |b - m| ≤ |a| * e := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  linarith

theorem large_bound
    (roughMu : ℕ → ℤ)
    (hmu_eq : ∀ d ≤ Dmax, roughMu d = if d.Coprime wheel then (ArithmeticFunction.moebius d : ℤ) else 0)
    (hwheel : ∀ t : ℝ, 0 ≤ t → |(wheelCount wheel t : ℝ) - alpha47 * t| ≤ err47)
    (habel : ∀ (c : ℕ → ℝ) {b u ρ E L : ℝ}, 0 < b → b ≤ u → 0 ≤ L + Real.log u →
      (∀ t ∈ Set.Icc b u, |abelCount c t - ρ * t| ≤ E) →
      |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * c k) -
        ((L + Real.log u) * ρ * u - (L + Real.log b) * abelCount c b - ρ * (u - b))| ≤
        E * (L + Real.log u + Real.log (u / b)))
    {x : ℕ} (hxB : B ≤ x) (hx13 : x / B ≤ Dmax) :
    (∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
        largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n) ≤
      alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu (x / B)
      + alpha47 * (B : ℝ) * M_real roughMu (x / B)
      - (wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu (x / B)
      + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu (x / B) - AL_real roughMu (x / B)) := by
  let c : ℕ → ℝ := fun k => if 0 < k ∧ k.Coprime wheel then (1 : ℝ) else 0
  let F : ℕ × ℕ → ℝ := fun p =>
    (rough wheel (ArithmeticFunction.moebius : AF) p.1) *
      (largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2) *
      (Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ))
  -- Step 1: Reindex LHS as sum over d in Icc 1 (x / B), m in Ioc B (x / d)
  have hsum_eq :
      (∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n) =
      ∑ d ∈ Icc 1 (x / B), (roughMu d : ℝ) *
        ∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m := by
    have hrange : range (x + 1) = insert 0 (Icc 1 x) := by
      ext n; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    let S := (Icc 1 x ×ˢ Icc 1 x).filter (fun p => p.1 * p.2 ≤ x)
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 x := by
      intro p hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
    have hfib : ∀ n ∈ Icc 1 x,
        D (rough wheel (ArithmeticFunction.moebius : AF) *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = n), F p := by
      intro n hn
      simp only [D, ArithmeticFunction.mul_apply]
      change (∑ p ∈ n.divisorsAntidiagonal, rough wheel (ArithmeticFunction.moebius : AF) p.1 *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2) * Real.log (n : ℝ) = _
      rw [Finset.sum_mul]
      have hset : n.divisorsAntidiagonal = S.filter (fun p => p.1 * p.2 = n) := by
        ext p
        simp only [Nat.mem_divisorsAntidiagonal, S, mem_filter, mem_product, mem_Icc]
        have hn1 := (mem_Icc.mp hn).1
        have hnx := (mem_Icc.mp hn).2
        constructor
        · rintro ⟨hmul, hne⟩
          have hp1 : 0 < p.1 := by by_contra h; simp [show p.1 = 0 by omega] at hmul; omega
          have hp2 : 0 < p.2 := by by_contra h; simp [show p.2 = 0 by omega] at hmul; omega
          have h1x : p.1 ≤ x := by nlinarith
          have h2x : p.2 ≤ x := by nlinarith
          exact ⟨⟨⟨⟨hp1, h1x⟩, ⟨hp2, h2x⟩⟩, by omega⟩, hmul⟩
        · rintro ⟨⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩, _⟩, hmul⟩
          exact ⟨hmul, by omega⟩
      rw [hset]
      apply Finset.sum_congr rfl
      intro p hp
      have hmul : p.1 * p.2 = n := (mem_filter.mp hp).2
      have hS := (mem_filter.mp hp).1
      simp only [S, mem_filter, mem_product, mem_Icc] at hS
      have hp1 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp2 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [F]
      rw [← hmul, Nat.cast_mul, Real.log_mul hp1 hp2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_fiberwise_of_maps_to hmaps]
    -- Restrict S to p.2 > B (where largeFactors is nonzero)
    let SB := S.filter (fun p => B < p.2)
    have hrestrict : ∑ p ∈ S, F p = ∑ p ∈ SB, F p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      simp only [mem_filter] at hnot
      have hle : ¬ B < p.2 := fun h => hnot ⟨hp, h⟩
      simp [F, largeFactors, hle]
    rw [hrestrict]
    -- Biject SB with (Icc 1 (x / B)).sigma (fun d => Ioc B (x / d))
    have hbij : ∑ p ∈ SB, F p = ∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d), F (d, m) := by
      rw [show (∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d), F (d, m)) =
          ∑ q ∈ (Icc 1 (x / B)).sigma (fun d => Ioc B (x / d)), F (q.1, q.2) from
        Finset.sum_sigma' _ _ _]
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [SB, S, mem_filter, mem_product, mem_Icc] at hp
        simp only [mem_sigma, mem_Icc, mem_Ioc]
        have hd : p.1 ≤ x / B := by
          have : p.1 * B ≤ x := by nlinarith [hp.1.2, hp.2]
          exact (Nat.le_div_iff_mul_le (by decide : 0 < B)).mpr this
        have hm : p.2 ≤ x / p.1 :=
          (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)
        exact ⟨⟨hp.1.1.1.1, hd⟩, ⟨hp.2, hm⟩⟩
      · intro a _ b _ h
        exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
      · intro q hq
        simp only [mem_sigma, mem_Icc, mem_Ioc] at hq
        refine ⟨(q.1, q.2), ?_, rfl⟩
        simp only [SB, S, mem_filter, mem_product, mem_Icc]
        have hmul : q.1 * q.2 ≤ x := by
          have := (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
          linarith
        have h1x : q.1 ≤ x := by nlinarith [hq.2.1, show 0 < B by decide]
        have h2x : q.2 ≤ x := by nlinarith [hq.1.1]
        exact ⟨⟨⟨⟨hq.1.1, h1x⟩, ⟨Nat.succ_le_of_lt (lt_trans (by decide : 0 < B) hq.2.1), h2x⟩⟩, hmul⟩, hq.2.1⟩
      · intro p _; rfl
    rw [hbij]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdle : d ≤ x / B := (mem_Icc.mp hd).2
    have hdDmax : d ≤ Dmax := le_trans hdle hx13
    have hmu_d : rough wheel (ArithmeticFunction.moebius : AF) d = (roughMu d : ℝ) := by
      rw [hmu_eq d hdDmax]
      change (if d.Coprime wheel then (ArithmeticFunction.moebius d : ℝ) else 0) = _
      split_ifs <;> simp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmB : B < m := (mem_Ioc.mp hm).1
    have hm0 : 0 < m := lt_trans (by decide) hmB
    have hlarge : largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B m = c m := by
      dsimp [largeFactors, rough, c]
      simp [hmB, hm0, hm0.ne']
    dsimp [F]
    rw [hmu_d, hlarge]
    ring
  rw [hsum_eq]
  -- Step 2: Bound each d-term using M847f.LogAbel.weighted
  have hBpos : (0 : ℝ) < (B : ℝ) := by norm_num [B]
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < B := by decide
    exact_mod_cast (lt_of_lt_of_le this hxB)
  have hterm : ∀ d ∈ Icc 1 (x / B),
      (roughMu d : ℝ) * (∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m) ≤
      (roughMu d : ℝ) * (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          alpha47 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) +
      |(roughMu d : ℝ)| * (err47 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ))) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdle : d ≤ x / B := (mem_Icc.mp hd).2
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hBu : (B : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      have : B * d ≤ x := by
        have := (Nat.le_div_iff_mul_le (by decide : 0 < B)).mp hdle
        linarith
      exact_mod_cast this
    have hlog_eq : Real.log (d : ℝ) + Real.log ((x : ℝ) / (d : ℝ)) = Real.log (x : ℝ) := by
      rw [Real.log_div hxpos.ne' hdpos.ne']; ring
    have hlog_nn : 0 ≤ Real.log (d : ℝ) + Real.log ((x : ℝ) / (d : ℝ)) := by
      rw [hlog_eq]
      apply Real.log_nonneg
      have : 1 ≤ B := by decide
      exact_mod_cast (this.trans hxB)
    have hab := habel c hBpos hBu hlog_nn (fun t ht => by
      rw [abelCount_eq_wheelCount]
      exact hwheel t (hBpos.le.trans ht.1))
    rw [Nat.floor_natCast, Nat.floor_div_eq_div, abelCount_eq_wheelCount, hlog_eq] at hab
    have hlog_div : Real.log ((x : ℝ) / (d : ℝ) / (B : ℝ)) =
        Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ) := by
      rw [Real.log_div (div_pos hxpos hdpos).ne' hBpos.ne', Real.log_div hxpos.ne' hdpos.ne']
      ring
    rw [hlog_div] at hab
    have hmain_eq : Real.log (x : ℝ) * alpha47 * ((x : ℝ) / (d : ℝ)) -
        (Real.log (d : ℝ) + Real.log (B : ℝ)) * (wheelCount wheel (B : ℝ) : ℝ) -
        alpha47 * ((x : ℝ) / (d : ℝ) - (B : ℝ)) =
        alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          alpha47 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
      ring
    have herr_eq : err47 * (Real.log (x : ℝ) + (Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ))) =
        err47 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)) := by
      ring
    rw [hmain_eq, herr_eq] at hab
    exact mul_bound_of_abs hab
  calc
    (∑ d ∈ Icc 1 (x / B), (roughMu d : ℝ) *
        ∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m)
        ≤ ∑ d ∈ Icc 1 (x / B),
          ((roughMu d : ℝ) * (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
              alpha47 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) +
          |(roughMu d : ℝ)| * (err47 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)))) :=
          Finset.sum_le_sum hterm
    _ = alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu (x / B)
        + alpha47 * (B : ℝ) * M_real roughMu (x / B)
        - (wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu (x / B)
        + err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu (x / B) - AL_real roughMu (x / B)) := by
          unfold H_real M_real L_real A_real AL_real
          simp only [mul_sub, Finset.mul_sum]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro d _
          ring


private theorem mul_bound_of_abs_lower {a b m e : ℝ} (h : |b - m| ≤ e) :
    a * m - |a| * e ≤ a * b := by
  have h1 : a * m - a * b = a * (m - b) := by ring
  have h2 : a * (m - b) ≤ |a * (m - b)| := le_abs_self _
  rw [abs_mul, abs_sub_comm] at h2
  have h3 : |a| * |b - m| ≤ |a| * e := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  linarith

theorem large_bound_lower
    (roughMu : ℕ → ℤ)
    (hmu_eq : ∀ d ≤ Dmax, roughMu d = if d.Coprime wheel then (ArithmeticFunction.moebius d : ℤ) else 0)
    (hwheel : ∀ t : ℝ, 0 ≤ t → |(wheelCount wheel t : ℝ) - alpha47 * t| ≤ err47)
    (habel : ∀ (c : ℕ → ℝ) {b u ρ E L : ℝ}, 0 < b → b ≤ u → 0 ≤ L + Real.log u →
      (∀ t ∈ Set.Icc b u, |abelCount c t - ρ * t| ≤ E) →
      |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * c k) -
        ((L + Real.log u) * ρ * u - (L + Real.log b) * abelCount c b - ρ * (u - b))| ≤
        E * (L + Real.log u + Real.log (u / b)))
    {x : ℕ} (hxB : B ≤ x) (hx13 : x / B ≤ Dmax) :
    alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu (x / B)
      + alpha47 * (B : ℝ) * M_real roughMu (x / B)
      - (wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu (x / B)
      - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu (x / B) - AL_real roughMu (x / B)) ≤
    (∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
        largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n) := by
  let c : ℕ → ℝ := fun k => if 0 < k ∧ k.Coprime wheel then (1 : ℝ) else 0
  let F : ℕ × ℕ → ℝ := fun p =>
    (rough wheel (ArithmeticFunction.moebius : AF) p.1) *
      (largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2) *
      (Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ))
  have hsum_eq :
      (∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n) =
      ∑ d ∈ Icc 1 (x / B), (roughMu d : ℝ) *
        ∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m := by
    have hrange : range (x + 1) = insert 0 (Icc 1 x) := by
      ext n; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    let S := (Icc 1 x ×ˢ Icc 1 x).filter (fun p => p.1 * p.2 ≤ x)
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 x := by
      intro p hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
    have hfib : ∀ n ∈ Icc 1 x,
        D (rough wheel (ArithmeticFunction.moebius : AF) *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = n), F p := by
      intro n hn
      simp only [D, ArithmeticFunction.mul_apply]
      change (∑ p ∈ n.divisorsAntidiagonal, rough wheel (ArithmeticFunction.moebius : AF) p.1 *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2) * Real.log (n : ℝ) = _
      rw [Finset.sum_mul]
      have hset : n.divisorsAntidiagonal = S.filter (fun p => p.1 * p.2 = n) := by
        ext p
        simp only [Nat.mem_divisorsAntidiagonal, S, mem_filter, mem_product, mem_Icc]
        have hn1 := (mem_Icc.mp hn).1
        have hnx := (mem_Icc.mp hn).2
        constructor
        · rintro ⟨hmul, hne⟩
          have hp1 : 0 < p.1 := by by_contra h; simp [show p.1 = 0 by omega] at hmul; omega
          have hp2 : 0 < p.2 := by by_contra h; simp [show p.2 = 0 by omega] at hmul; omega
          have h1x : p.1 ≤ x := by nlinarith
          have h2x : p.2 ≤ x := by nlinarith
          exact ⟨⟨⟨⟨hp1, h1x⟩, ⟨hp2, h2x⟩⟩, by omega⟩, hmul⟩
        · rintro ⟨⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩, _⟩, hmul⟩
          exact ⟨hmul, by omega⟩
      rw [hset]
      apply Finset.sum_congr rfl
      intro p hp
      have hmul : p.1 * p.2 = n := (mem_filter.mp hp).2
      have hS := (mem_filter.mp hp).1
      simp only [S, mem_filter, mem_product, mem_Icc] at hS
      have hp1 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp2 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [F]
      rw [← hmul, Nat.cast_mul, Real.log_mul hp1 hp2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_fiberwise_of_maps_to hmaps]
    let SB := S.filter (fun p => B < p.2)
    have hrestrict : ∑ p ∈ S, F p = ∑ p ∈ SB, F p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      simp only [mem_filter] at hnot
      have hle : ¬ B < p.2 := fun h => hnot ⟨hp, h⟩
      simp [F, largeFactors, hle]
    rw [hrestrict]
    have hbij : ∑ p ∈ SB, F p = ∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d), F (d, m) := by
      rw [show (∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d), F (d, m)) =
          ∑ q ∈ (Icc 1 (x / B)).sigma (fun d => Ioc B (x / d)), F (q.1, q.2) from
        Finset.sum_sigma' _ _ _]
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [SB, S, mem_filter, mem_product, mem_Icc] at hp
        simp only [mem_sigma, mem_Icc, mem_Ioc]
        have hd : p.1 ≤ x / B := by
          have : p.1 * B ≤ x := by nlinarith [hp.1.2, hp.2]
          exact (Nat.le_div_iff_mul_le (by decide : 0 < B)).mpr this
        have hm : p.2 ≤ x / p.1 :=
          (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)
        exact ⟨⟨hp.1.1.1.1, hd⟩, ⟨hp.2, hm⟩⟩
      · intro a _ b _ h
        exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
      · intro q hq
        simp only [mem_sigma, mem_Icc, mem_Ioc] at hq
        refine ⟨(q.1, q.2), ?_, rfl⟩
        simp only [SB, S, mem_filter, mem_product, mem_Icc]
        have hmul : q.1 * q.2 ≤ x := by
          have := (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
          linarith
        have h1x : q.1 ≤ x := by nlinarith [hq.2.1, show 0 < B by decide]
        have h2x : q.2 ≤ x := by nlinarith [hq.1.1]
        exact ⟨⟨⟨⟨hq.1.1, h1x⟩, ⟨Nat.succ_le_of_lt (lt_trans (by decide : 0 < B) hq.2.1), h2x⟩⟩, hmul⟩, hq.2.1⟩
      · intro p _; rfl
    rw [hbij]
    apply Finset.sum_congr rfl
    intro d hd
    have hdle : d ≤ x / B := (mem_Icc.mp hd).2
    have hdD : d ≤ Dmax := le_trans hdle hx13
    have hmu_d : rough wheel (ArithmeticFunction.moebius : AF) d = (roughMu d : ℝ) := by
      rw [hmu_eq d hdD]
      change (if d.Coprime wheel then (ArithmeticFunction.moebius d : ℝ) else 0) = _
      split_ifs <;> simp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmB : B < m := (mem_Ioc.mp hm).1
    have hm0 : 0 < m := lt_trans (by decide) hmB
    have hlarge : largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B m = c m := by
      dsimp [largeFactors, rough, c]
      simp [hmB, hm0, hm0.ne']
    dsimp [F]
    rw [hmu_d, hlarge]
    ring
  rw [hsum_eq]
  have hBpos : (0 : ℝ) < (B : ℝ) := by norm_num [B]
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < B := by decide
    exact_mod_cast (lt_of_lt_of_le this hxB)
  have hterm : ∀ d ∈ Icc 1 (x / B),
      (roughMu d : ℝ) * (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          alpha47 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) -
      |(roughMu d : ℝ)| * (err47 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ))) ≤
      (roughMu d : ℝ) * (∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdle : d ≤ x / B := (mem_Icc.mp hd).2
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hBu : (B : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      have : B * d ≤ x := by
        have := (Nat.le_div_iff_mul_le (by decide : 0 < B)).mp hdle
        linarith
      exact_mod_cast this
    have hlog_eq : Real.log (d : ℝ) + Real.log ((x : ℝ) / (d : ℝ)) = Real.log (x : ℝ) := by
      rw [Real.log_div hxpos.ne' hdpos.ne']; ring
    have hlog_nn : 0 ≤ Real.log (d : ℝ) + Real.log ((x : ℝ) / (d : ℝ)) := by
      rw [hlog_eq]; apply Real.log_nonneg
      have : 1 ≤ B := by decide
      exact_mod_cast (this.trans hxB)
    have hab := habel c hBpos hBu hlog_nn (fun t ht => by
      rw [abelCount_eq_wheelCount]
      exact hwheel t (hBpos.le.trans ht.1))
    rw [Nat.floor_natCast, Nat.floor_div_eq_div, abelCount_eq_wheelCount, hlog_eq] at hab
    have hlog_div : Real.log ((x : ℝ) / (d : ℝ) / (B : ℝ)) =
        Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ) := by
      rw [Real.log_div (div_pos hxpos hdpos).ne' hBpos.ne', Real.log_div hxpos.ne' hdpos.ne']
      ring
    rw [hlog_div] at hab
    have hmain_eq : Real.log (x : ℝ) * alpha47 * ((x : ℝ) / (d : ℝ)) -
        (Real.log (d : ℝ) + Real.log (B : ℝ)) * (wheelCount wheel (B : ℝ) : ℝ) -
        alpha47 * ((x : ℝ) / (d : ℝ) - (B : ℝ)) =
        alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          alpha47 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
      ring
    have herr_eq : err47 * (Real.log (x : ℝ) + (Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ))) =
        err47 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)) := by
      ring
    rw [hmain_eq, herr_eq] at hab
    exact mul_bound_of_abs_lower hab
  calc
    alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu (x / B)
        + alpha47 * (B : ℝ) * M_real roughMu (x / B)
        - (wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu (x / B)
        - err47 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu (x / B) - AL_real roughMu (x / B))
        = ∑ d ∈ Icc 1 (x / B),
          ((roughMu d : ℝ) * (alpha47 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
              alpha47 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) -
          |(roughMu d : ℝ)| * (err47 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)))) := by
            unfold H_real M_real L_real A_real AL_real
            simp only [mul_sub, Finset.mul_sum]
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro d _
            ring
    _ ≤ ∑ d ∈ Icc 1 (x / B), (roughMu d : ℝ) *
          ∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m :=
        Finset.sum_le_sum hterm

end M847f.LargeGrouped


end

-- ==================== m847f_micro_sieve.lean ====================

noncomputable section

namespace M847f.MicroAnchor
open M847f.Const

open Finset

def stepR : ℕ := 79452287294332797896074817041

def rowAnchorLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, r, p, acc =>
      let acc' := if r % 2 = 1 then (acc * p) >>> 96 else acc
      rowAnchorLoop k (r / 2) ((p * p) >>> 96) acc'

def rowAnchor (r : ℕ) : ℕ := rowAnchorLoop 14 r stepR Q

def poly3 (s : ℕ) : ℕ :=
  ((1 : ℕ) <<< 34) * (6 * M ^ 3 + 6 * M ^ 2 * s + 3 * M * s ^ 2 + s ^ 3) / (6 * M ^ 3)

def edge (r t : ℕ) : ℕ := ((rowAnchor r >>> 69) * poly3 (t + 1)) >>> 61

private theorem nat_div_lower {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) (b := b) hb
    linarith
  have hltR : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
  exact hltR

private theorem shr_bounds (k a : ℕ) :
    (a : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 < ((a >>> k : ℕ) : ℝ) ∧
    ((a >>> k : ℕ) : ℝ) ≤ (a : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  exact ⟨nat_div_lower (a := a) hp, Nat.cast_div_le⟩

theorem stepR_bounds :
    (Q : ℝ) * Real.exp (1 / 354 : ℝ) * (1 - 1 / (Q : ℝ)) ≤ (stepR : ℝ) ∧
    (stepR : ℝ) ≤ (Q : ℝ) * Real.exp (1 / 354 : ℝ) := by
  have hlo : ∑ k ∈ range 12, (1 / 354 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (1 / 354 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by positivity) 12
  have hbd := Real.exp_bound (x := (1 / 354 : ℝ)) (n := 12)
    (by norm_num : |(1 / 354 : ℝ)| ≤ 1) (by decide : 0 < 12)
  have hhi : Real.exp (1 / 354 : ℝ) ≤
      (∑ k ∈ range 12, (1 / 354 : ℝ) ^ k / (k.factorial : ℝ)) +
        |(1 / 354 : ℝ)| ^ 12 * ((12 + 1 : ℕ) / ((12).factorial * 12 : ℝ)) := by
    linarith [(abs_sub_le_iff.mp hbd).1]
  let D11 : ℕ := 354 ^ 11 * (11).factorial
  let N11 : ℕ := ∑ k ∈ range 12, 354 ^ (11 - k) * ((11).factorial / k.factorial)
  have hD11pos : (0 : ℝ) < (D11 : ℝ) := by dsimp [D11]; positivity
  have hsum_eq : ∑ k ∈ range 12, (1 / 354 : ℝ) ^ k / (k.factorial : ℝ) = (N11 : ℝ) / (D11 : ℝ) := by
    rw [show (N11 : ℝ) = ∑ k ∈ range 12, ((354 ^ (11 - k) * ((11).factorial / k.factorial) : ℕ) : ℝ) by
      dsimp [N11]; push_cast; rfl]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hk11 : k ≤ 11 := by simp only [Finset.mem_range] at hk; omega
    have hdvd : k.factorial ∣ (11).factorial := Nat.factorial_dvd_factorial hk11
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h344 : (354 : ℝ) ^ (11 - k) * (354 : ℝ) ^ k = (354 : ℝ) ^ 11 := by
      rw [← pow_add, Nat.sub_add_cancel hk11]
    have hfac_mul : (((11).factorial / k.factorial : ℕ) : ℝ) * (k.factorial : ℝ) = ((11).factorial : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hD11 : (D11 : ℝ) = (354 : ℝ) ^ 11 * ((11).factorial : ℝ) := by
      dsimp only [D11]; rw [Nat.cast_mul, Nat.cast_pow]; norm_num
    rw [hD11, one_div_pow, div_div, Nat.cast_mul, Nat.cast_pow]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc (1 : ℝ) * ((354 : ℝ) ^ 11 * ((11).factorial : ℝ))
        = ((354 : ℝ) ^ (11 - k) * (354 : ℝ) ^ k) * ((((11).factorial / k.factorial : ℕ) : ℝ) * (k.factorial : ℝ)) := by
            rw [h344, hfac_mul]; ring
      _ = ((354 : ℝ) ^ (11 - k) * (((11).factorial / k.factorial : ℕ) : ℝ)) * ((354 : ℝ) ^ k * (k.factorial : ℝ)) := by ring
  have hnum_lo : (stepR : ℝ) ≤ (Q : ℝ) * ∑ k ∈ range 12, (1 / 354 : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [hsum_eq, ← mul_div_assoc, le_div_iff₀ hD11pos]
    exact_mod_cast (by decide +kernel : stepR * D11 ≤ Q * N11)
  have hnum_hi :
      (Q : ℝ) * ((∑ k ∈ range 12, (1 / 354 : ℝ) ^ k / (k.factorial : ℝ)) +
        |(1 / 354 : ℝ)| ^ 12 * ((12 + 1 : ℕ) / ((12).factorial * 12 : ℝ))) ≤ (stepR : ℝ) + 1 := by
    have hrem_eq : |(1 / 354 : ℝ)| ^ 12 * ((12 + 1 : ℕ) / ((12).factorial * 12 : ℝ)) =
        (13 : ℝ) / ((D11 * 50976 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 354), one_div_pow]
      have hfac12 : (12).factorial = 12 * (11).factorial := Nat.factorial_succ 11
      have hden : ((D11 * 50976 : ℕ) : ℝ) = (354 : ℝ) ^ 12 * (((12).factorial : ℝ) * 12) := by
        dsimp [D11]; rw [hfac12]; push_cast; ring
      rw [hden]; push_cast; field_simp
    rw [hsum_eq, hrem_eq]
    have hcomb : (N11 : ℝ) / (D11 : ℝ) + (13 : ℝ) / ((D11 * 50976 : ℕ) : ℝ) =
        ((N11 * 50976 + 13 : ℕ) : ℝ) / ((D11 * 50976 : ℕ) : ℝ) := by
      push_cast; field_simp [hD11pos.ne']
    rw [hcomb, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < ((D11 * 50976 : ℕ) : ℝ))]
    have hnat : Q * (N11 * 50976 + 13) ≤ (stepR + 1) * (D11 * 50976) := by decide +kernel
    exact_mod_cast hnat
  have hQpos : (0 : ℝ) < Q := by norm_num [Q]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (1 / 354 : ℝ) := by
    have := Real.add_one_le_exp (1 / 354 : ℝ); linarith
  constructor
  · have h1 : (Q : ℝ) * Real.exp (1 / 354 : ℝ) ≤ (stepR : ℝ) + 1 := by
      have hm := mul_le_mul_of_nonneg_left hhi hQpos.le
      linarith
    have h2 : (Q : ℝ) * Real.exp (1 / 354 : ℝ) * (1 - 1 / (Q : ℝ)) =
        (Q : ℝ) * Real.exp (1 / 354 : ℝ) - Real.exp (1 / 354 : ℝ) := by
      field_simp [hQpos.ne']
    linarith
  · have hm := mul_le_mul_of_nonneg_left hlo hQpos.le
    linarith

private theorem mulQ_step {a b : ℕ} {u v ea eb : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hea : 0 ≤ ea) (heb : 0 ≤ eb)
    (ha_lo : (Q : ℝ) * Real.exp u * (1 - ea) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (Q : ℝ) * Real.exp u)
    (hb_lo : (Q : ℝ) * Real.exp v * (1 - eb) ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (Q : ℝ) * Real.exp v) :
    (Q : ℝ) * Real.exp (u + v) * (1 - (ea + eb + 1 / (Q : ℝ))) ≤ (((a * b) >>> 96 : ℕ) : ℝ) ∧
    (((a * b) >>> 96 : ℕ) : ℝ) ≤ (Q : ℝ) * Real.exp (u + v) := by
  have hQpos : (0 : ℝ) < Q := by norm_num [Q]
  have hs := shr_bounds 96 (a * b)
  change ((a * b : ℕ) : ℝ) / (Q : ℝ) - 1 < (((a * b) >>> 96 : ℕ) : ℝ) ∧
      (((a * b) >>> 96 : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) / (Q : ℝ) at hs
  have hexp_uv : 1 ≤ Real.exp (u + v) := Real.one_le_exp (by linarith)
  have hmul_exp : Real.exp u * Real.exp v = Real.exp (u + v) := (Real.exp_add u v).symm
  constructor
  · by_cases hpos : 0 ≤ 1 - (ea + eb + 1 / (Q : ℝ))
    · have h1ea : 0 ≤ 1 - ea := by linarith [show (0 : ℝ) < 1 / (Q : ℝ) by positivity]
      have h1eb : 0 ≤ 1 - eb := by linarith [show (0 : ℝ) < 1 / (Q : ℝ) by positivity]
      have hprod : ((Q : ℝ) * Real.exp u * (1 - ea)) * ((Q : ℝ) * Real.exp v * (1 - eb)) ≤
          ((a * b : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul ha_lo hb_lo (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hprod hQpos.le
      have hsimp : ((Q : ℝ) * Real.exp u * (1 - ea)) * ((Q : ℝ) * Real.exp v * (1 - eb)) / (Q : ℝ) =
          (Q : ℝ) * Real.exp (u + v) * ((1 - ea) * (1 - eb)) := by
        rw [← hmul_exp]; field_simp [hQpos.ne']
      have h12 : 1 - (ea + eb) ≤ (1 - ea) * (1 - eb) := by nlinarith
      have h3 : (Q : ℝ) * Real.exp (u + v) * (1 - (ea + eb + 1 / (Q : ℝ))) =
          (Q : ℝ) * Real.exp (u + v) * (1 - (ea + eb)) - Real.exp (u + v) := by
        field_simp [hQpos.ne']; ring
      have h4 : (Q : ℝ) * Real.exp (u + v) * (1 - (ea + eb)) ≤
          (Q : ℝ) * Real.exp (u + v) * ((1 - ea) * (1 - eb)) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
      linarith [hs.1, hdiv, hsimp, h3, h4, hexp_uv]
    · have hneg : (Q : ℝ) * Real.exp (u + v) * (1 - (ea + eb + 1 / (Q : ℝ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hpos)
      exact hneg.trans (by positivity)
  · have hprod : ((a * b : ℕ) : ℝ) ≤ ((Q : ℝ) * Real.exp u) * ((Q : ℝ) * Real.exp v) := by
      push_cast
      exact mul_le_mul ha_hi hb_hi (by positivity) (by positivity)
    have hdiv : ((a * b : ℕ) : ℝ) / (Q : ℝ) ≤ (Q : ℝ) * Real.exp (u + v) := by
      rw [div_le_iff₀ hQpos, ← hmul_exp]
      linarith
    exact hs.2.trans hdiv

private theorem rowAnchorLoop_bounds :
    ∀ (k j r p acc : ℕ) (v ea : ℝ),
      0 ≤ v → 0 ≤ ea →
      ((Q : ℝ) * Real.exp (((2 ^ j : ℕ) : ℝ) / 354) * (1 - ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q : ℝ)) ≤ (p : ℝ)) →
      ((p : ℝ) ≤ (Q : ℝ) * Real.exp (((2 ^ j : ℕ) : ℝ) / 354)) →
      ((Q : ℝ) * Real.exp v * (1 - ea) ≤ (acc : ℝ)) →
      ((acc : ℝ) ≤ (Q : ℝ) * Real.exp v) →
      (Q : ℝ) * Real.exp (v + ((r % 2 ^ k * 2 ^ j : ℕ) : ℝ) / 354) *
          (1 - (ea + ((2 * (r % 2 ^ k * 2 ^ j) : ℕ) : ℝ) / (Q : ℝ))) ≤
        (rowAnchorLoop k r p acc : ℝ) ∧
      (rowAnchorLoop k r p acc : ℝ) ≤
        (Q : ℝ) * Real.exp (v + ((r % 2 ^ k * 2 ^ j : ℕ) : ℝ) / 354) := by
  intro k
  induction k with
  | zero =>
    intro j r p acc v ea _ _ _ _ halo hahi
    simp only [rowAnchorLoop, pow_zero, Nat.mod_one, zero_mul, Nat.cast_zero, zero_div, add_zero]
    exact ⟨by simpa using halo, hahi⟩
  | succ k ih =>
    intro j r p acc v ea hv hea hplo hphi halo hahi
    have hQpos : (0 : ℝ) < Q := by norm_num [Q]
    have hs : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) / 354 := by positivity
    have hep : (0 : ℝ) ≤ ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q : ℝ) := by positivity
    have hsq := mulQ_step hs hs hep hep hplo hphi hplo hphi
    have h2j : ((2 ^ j : ℕ) : ℝ) / 354 + ((2 ^ j : ℕ) : ℝ) / 354 = ((2 ^ (j + 1) : ℕ) : ℝ) / 354 := by
      push_cast; rw [pow_succ]; ring
    have he2j : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q : ℝ) + ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) =
        ((2 ^ (j + 1 + 1) - 1 : ℕ) : ℝ) / (Q : ℝ) := by
      have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (j + 1 + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1, Nat.cast_sub h2]
      push_cast
      rw [pow_succ (2 : ℝ) (j + 1)]
      field_simp [hQpos.ne']
      ring
    simp only [Nat.cast_one] at hsq
    rw [h2j, he2j] at hsq
    have hmod_decomp : r % 2 ^ (k + 1) = r % 2 + 2 * ((r / 2) % 2 ^ k) := by
      have h1 := Nat.div_add_mod r 2
      have h2 := Nat.div_add_mod (r / 2) (2 ^ k)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have hr_eq : r = (r % 2 + 2 * ((r / 2) % 2 ^ k)) + 2 ^ (k + 1) * ((r / 2) / 2 ^ k) := by
        rw [hpow]; linarith
      have hlt : r % 2 + 2 * ((r / 2) % 2 ^ k) < 2 ^ (k + 1) := by
        have := Nat.mod_lt r (by decide : 0 < 2)
        have := Nat.mod_lt (r / 2) (Nat.two_pow_pos k)
        rw [hpow]; omega
      conv_lhs => rw [hr_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hmul_decomp : r % 2 ^ (k + 1) * 2 ^ j =
        (r % 2) * 2 ^ j + ((r / 2) % 2 ^ k) * 2 ^ (j + 1) := by
      rw [hmod_decomp, add_mul, pow_succ]
      ring
    simp only [rowAnchorLoop]
    by_cases hbit : r % 2 = 1
    · simp only [hbit, ↓reduceIte]
      have hacc := mulQ_step hv hs hea hep halo hahi hplo hphi
      have he_acc : ea + ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) =
          ea + ((2 * 2 ^ j : ℕ) : ℝ) / (Q : ℝ) := by
        have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        rw [Nat.cast_sub h1]
        push_cast
        rw [pow_succ (2 : ℝ) j]
        field_simp [hQpos.ne']
        ring
      simp only [Nat.cast_one] at hacc
      rw [he_acc] at hacc
      have hrec := ih (j + 1) (r / 2) ((p * p) >>> 96) ((acc * p) >>> 96)
        (v + ((2 ^ j : ℕ) : ℝ) / 354) (ea + ((2 * 2 ^ j : ℕ) : ℝ) / (Q : ℝ))
        (by linarith) (by positivity) hsq.1 hsq.2 hacc.1 hacc.2
      have hv_eq : v + ((2 ^ j : ℕ) : ℝ) / 354 + (((r / 2) % 2 ^ k * 2 ^ (j + 1) : ℕ) : ℝ) / 354 =
          v + ((r % 2 ^ (k + 1) * 2 ^ j : ℕ) : ℝ) / 354 := by
        rw [hmul_decomp, hbit, one_mul]; push_cast; ring
      have hea_eq : ea + ((2 * 2 ^ j : ℕ) : ℝ) / (Q : ℝ) +
          ((2 * ((r / 2) % 2 ^ k * 2 ^ (j + 1)) : ℕ) : ℝ) / (Q : ℝ) =
          ea + ((2 * (r % 2 ^ (k + 1) * 2 ^ j) : ℕ) : ℝ) / (Q : ℝ) := by
        rw [hmul_decomp, hbit, one_mul]; push_cast; ring
      rwa [hv_eq, hea_eq] at hrec
    · have hb0 : r % 2 = 0 := by omega
      simp only [hbit, ↓reduceIte]
      have hrec := ih (j + 1) (r / 2) ((p * p) >>> 96) acc v ea hv hea hsq.1 hsq.2 halo hahi
      have hv_eq : v + (((r / 2) % 2 ^ k * 2 ^ (j + 1) : ℕ) : ℝ) / 354 =
          v + ((r % 2 ^ (k + 1) * 2 ^ j : ℕ) : ℝ) / 354 := by
        rw [hmul_decomp, hb0, zero_mul, zero_add]
      have hea_eq : ea + ((2 * ((r / 2) % 2 ^ k * 2 ^ (j + 1)) : ℕ) : ℝ) / (Q : ℝ) =
          ea + ((2 * (r % 2 ^ (k + 1) * 2 ^ j) : ℕ) : ℝ) / (Q : ℝ) := by
        rw [hmul_decomp, hb0, zero_mul, zero_add]
      rwa [hv_eq, hea_eq] at hrec

theorem rowAnchor_bounds {r : ℕ} (hr : r < 16384) :
    (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - ((2 * r : ℕ) : ℝ) / (Q : ℝ)) ≤ (rowAnchor r : ℝ) ∧
    (rowAnchor r : ℝ) ≤ (Q : ℝ) * Real.exp ((r : ℝ) / 354) := by
  unfold rowAnchor
  have hmod : r % 16384 = r := Nat.mod_eq_of_lt hr
  have hs := stepR_bounds
  have h := rowAnchorLoop_bounds 14 0 r stepR Q 0 0 le_rfl le_rfl
    (by simpa using hs.1) (by simpa using hs.2) (by simp) (by simp)
  simpa [hmod] using h

theorem poly3_mono {s t : ℕ} (h : s ≤ t) : poly3 s ≤ poly3 t := by
  unfold poly3
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  have h2 : s ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : s ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left h 3
  nlinarith

theorem poly3_lt (s : ℕ) (hs : s ≤ R) : poly3 s < 2 ^ 35 := by
  have hmono : poly3 s ≤ poly3 R := poly3_mono hs
  have hR : poly3 R < 2 ^ 35 := by decide +kernel
  omega

theorem poly3_bounds {s : ℕ} (hs : s ≤ R) :
    Real.exp ((s : ℝ) / (M : ℝ)) * (1 - 7 / (10 : ℝ) ^ 11) ≤ (poly3 s : ℝ) / (2 : ℝ) ^ 34 ∧
    (poly3 s : ℝ) / (2 : ℝ) ^ 34 ≤ Real.exp ((s : ℝ) / (M : ℝ)) := by
  let u : ℝ := (s : ℝ) / (M : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 354 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by norm_num [M] : (0 : ℝ) < M) (by norm_num)]
    have hsR : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs
    have hRM : (R : ℝ) * 354 = (M : ℝ) := by norm_num [R, M]
    linarith
  have hP_eq : ((6 * (M : ℝ) ^ 3 + 6 * (M : ℝ) ^ 2 * (s : ℝ) + 3 * (M : ℝ) * (s : ℝ) ^ 2 + (s : ℝ) ^ 3)) /
      (6 * (M : ℝ) ^ 3) = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    have hMpos : (M : ℝ) ≠ 0 := by norm_num [M]
    dsimp [u]
    field_simp [hMpos]
    ring
  have hden_pos : 0 < 6 * M ^ 3 := by decide
  have h34 : (((1 : ℕ) <<< 34 : ℕ) : ℝ) = (2 : ℝ) ^ 34 := by norm_num
  have hdiv_hi : (poly3 s : ℝ) ≤ (2 : ℝ) ^ 34 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
    unfold poly3
    have h1 : (((((1 : ℕ) <<< 34) * (6 * M ^ 3 + 6 * M ^ 2 * s + 3 * M * s ^ 2 + s ^ 3)) / (6 * M ^ 3) : ℕ) : ℝ) ≤
        ((((1 : ℕ) <<< 34) * (6 * M ^ 3 + 6 * M ^ 2 * s + 3 * M * s ^ 2 + s ^ 3) : ℕ) : ℝ) / ((6 * M ^ 3 : ℕ) : ℝ) :=
      Nat.cast_div_le
    rw [Nat.cast_mul, h34] at h1
    push_cast at h1
    rw [mul_div_assoc, hP_eq] at h1
    exact h1
  have hdiv_lo : (2 : ℝ) ^ 34 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - 1 < (poly3 s : ℝ) := by
    unfold poly3
    have h1 := nat_div_lower (a := ((1 : ℕ) <<< 34) * (6 * M ^ 3 + 6 * M ^ 2 * s + 3 * M * s ^ 2 + s ^ 3)) hden_pos
    rw [Nat.cast_mul, h34] at h1
    push_cast at h1
    rw [mul_div_assoc, hP_eq] at h1
    exact h1
  have hsum4 : ∑ k ∈ range 4, u ^ k / (k.factorial : ℝ) = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hexp_lo : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    rw [← hsum4]; exact Real.sum_le_exp_of_nonneg hu0 4
  have hbd := Real.exp_bound (x := u) (n := 4)
    (by rw [abs_of_nonneg hu0]; linarith) (by decide : 0 < 4)
  have hexp_hi : Real.exp u ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96 : ℝ) := by
    rw [hsum4, abs_of_nonneg hu0] at hbd
    have h596 : ((4 + 1 : ℕ) : ℝ) / ((4).factorial * 4 : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
    linarith [(abs_sub_le_iff.mp hbd).1, h596]
  have hu4 : u ^ 4 * (5 / 96 : ℝ) ≤ (1 / 354 : ℝ) ^ 4 * (5 / 96 : ℝ) := by
    have hp := pow_le_pow_left₀ hu0 hu1 4
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu0
  have hexp_le2 : Real.exp u ≤ 2 := by
    have : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96 : ℝ) ≤ 2 := by
      have : u ^ 2 ≤ (1 / 354 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
      have : u ^ 3 ≤ (1 / 354 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
      linarith
    linarith
  constructor
  · have h234 : (0 : ℝ) < (2 : ℝ) ^ 34 := by positivity
    have hlo' : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - 1 / (2 : ℝ) ^ 34 < (poly3 s : ℝ) / (2 : ℝ) ^ 34 := by
      rw [lt_div_iff₀ h234]; field_simp [h234.ne']; linarith
    have hrem : (1 / 354 : ℝ) ^ 4 * (5 / 96 : ℝ) + 1 / (2 : ℝ) ^ 34 ≤ 7 / (10 : ℝ) ^ 11 := by norm_num
    nlinarith [hexp_hi, hu4, hlo', hrem, hexp_ge1]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 34)]
    nlinarith [hdiv_hi, hexp_lo]

theorem edge_le_exp {r t : ℕ} (hr : r < 16384) (ht : t < R) :
    (edge r t : ℝ) ≤ Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) := by
  unfold edge
  have h1 := (shr_bounds 61 ((rowAnchor r >>> 69) * poly3 (t + 1))).2
  have hA := (shr_bounds 69 (rowAnchor r)).2
  have hra := (rowAnchor_bounds hr).2
  have hp := (poly3_bounds (by omega : t + 1 ≤ R)).2
  have hQ : (Q : ℝ) = ((2 ^ 69 : ℕ) : ℝ) * (2 : ℝ) ^ 27 := by norm_num [Q]
  have hA_le : ((rowAnchor r >>> 69 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) := by
    have : (rowAnchor r : ℝ) / ((2 ^ 69 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) := by
      rw [div_le_iff₀ (by positivity)]
      have heq : (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) * ((2 ^ 69 : ℕ) : ℝ) = (Q : ℝ) * Real.exp ((r : ℝ) / 354) := by
        rw [hQ]; ring
      linarith
    exact hA.trans this
  have hp_le : (poly3 (t + 1) : ℝ) ≤ (2 : ℝ) ^ 34 * Real.exp (((t + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    rw [div_le_iff₀ (by positivity)] at hp
    linarith
  have hprod : (((rowAnchor r >>> 69) * poly3 (t + 1) : ℕ) : ℝ) ≤
      ((2 ^ 61 : ℕ) : ℝ) * Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    rw [Nat.cast_mul]
    have hm := mul_le_mul hA_le hp_le (by positivity) (by positivity)
    have hexp : Real.exp ((r : ℝ) / 354) * Real.exp (((t + 1 : ℕ) : ℝ) / (M : ℝ)) =
        Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      have hMR : (M : ℝ) = 354 * (R : ℝ) := by norm_num [M, R]
      have hRne : (R : ℝ) ≠ 0 := by norm_num [R]
      push_cast
      rw [hMR]
      field_simp [hRne]
      ring
    have hpow : (2 : ℝ) ^ 27 * (2 : ℝ) ^ 34 = ((2 ^ 61 : ℕ) : ℝ) := by norm_num
    refine hm.trans (le_of_eq ?_)
    rw [← hexp, ← hpow]; ring
  have hdiv : (((rowAnchor r >>> 69) * poly3 (t + 1) : ℕ) : ℝ) / ((2 ^ 61 : ℕ) : ℝ) ≤
      Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact h1.trans hdiv

theorem exp_le_edge_succ {r t : ℕ} (hr_lo : 1404 ≤ r) (hr_hi : r < 9000) (ht : t < R) :
    Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ) - (1 / 280 : ℝ) / (M : ℝ)) < (edge r t : ℝ) + 1 := by
  unfold edge
  have h1 := (shr_bounds 61 ((rowAnchor r >>> 69) * poly3 (t + 1))).1
  have hA_lo := (shr_bounds 69 (rowAnchor r)).1
  have hra_lo := (rowAnchor_bounds (by omega : r < 16384)).1
  have hp_lo := (poly3_bounds (by omega : t + 1 ≤ R)).1
  have hQ : (Q : ℝ) = ((2 ^ 69 : ℕ) : ℝ) * (2 : ℝ) ^ 27 := by norm_num [Q]
  have h2r : ((2 * r : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / (10 : ℝ) ^ 24 := by
    have : (2 * r : ℝ) ≤ 18000 := by exact_mod_cast (show 2 * r ≤ 18000 by omega)
    have hQge : (Q : ℝ) ≥ 18000 * (10 : ℝ) ^ 24 := by norm_num [Q]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have hexp_r_ge : (52 : ℝ) ≤ Real.exp ((r : ℝ) / 354) := by
    have h1404 : (1404 : ℝ) / 354 ≤ (r : ℝ) / 354 := by
      have : (1404 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
      linarith
    have hstep : (52 : ℝ) ≤ Real.exp (1404 / 354 : ℝ) := by
      have h10 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 396 / 1000) 4
      have hnum : (742378 / 500000 : ℝ) ≤ ∑ k ∈ range 4, (396 / 1000 : ℝ) ^ k / (k.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hbase : (742378 / 500000 : ℝ) ≤ Real.exp (396 / 1000 : ℝ) := hnum.trans h10
      have hpow : (52 : ℝ) ≤ (742378 / 500000 : ℝ) ^ (10 : ℕ) := by norm_num
      have hpow2 : (742378 / 500000 : ℝ) ^ (10 : ℕ) ≤ Real.exp (396 / 1000 : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hbase 10
      rw [← Real.exp_nat_mul] at hpow2
      exact (hpow.trans hpow2).trans (Real.exp_le_exp.mpr (by norm_num))
    exact hstep.trans (Real.exp_le_exp.mpr h1404)
  have hA_bound : (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) * (1 - 15 / (10 : ℝ) ^ 11) ≤
      ((rowAnchor r >>> 69 : ℕ) : ℝ) := by
    have hdiv : (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / (10 : ℝ) ^ 24) / ((2 ^ 69 : ℕ) : ℝ) ≤
        (rowAnchor r : ℝ) / ((2 ^ 69 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hm : (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / (10 : ℝ) ^ 24) ≤
          (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - ((2 * r : ℕ) : ℝ) / (Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hm.trans hra_lo
    have hsimp : (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / (10 : ℝ) ^ 24) / ((2 ^ 69 : ℕ) : ℝ) =
        (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) * (1 - 1 / (10 : ℝ) ^ 24) := by
      rw [hQ]; have hpos : ((2 ^ 69 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) * (149 / (10 : ℝ) ^ 12) := by
      have : (2 : ℝ) ^ 27 * 52 * (149 / (10 : ℝ) ^ 12) ≥ 1 := by norm_num
      nlinarith [hexp_r_ge]
    linarith [hA_lo, hdiv, hsimp, h1_le]
  have hp_bound : (2 : ℝ) ^ 34 * Real.exp (((t + 1 : ℕ) : ℝ) / (M : ℝ)) * (1 - 7 / (10 : ℝ) ^ 11) ≤
      (poly3 (t + 1) : ℝ) := by
    rw [le_div_iff₀ (by positivity)] at hp_lo
    linarith
  have hprod : ((2 ^ 61 : ℕ) : ℝ) * Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) *
      ((1 - 15 / (10 : ℝ) ^ 11) * (1 - 7 / (10 : ℝ) ^ 11)) ≤
      (((rowAnchor r >>> 69) * poly3 (t + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have hm := mul_le_mul hA_bound hp_bound (by positivity) (by positivity)
    have hexp : Real.exp ((r : ℝ) / 354) * Real.exp (((t + 1 : ℕ) : ℝ) / (M : ℝ)) =
        Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      have hMR : (M : ℝ) = 354 * (R : ℝ) := by norm_num [M, R]
      have hRne : (R : ℝ) ≠ 0 := by norm_num [R]
      push_cast; rw [hMR]; field_simp [hRne]; ring
    have hpow : (2 : ℝ) ^ 27 * (2 : ℝ) ^ 34 = ((2 ^ 61 : ℕ) : ℝ) := by norm_num
    refine le_trans (le_of_eq ?_) hm
    rw [← hexp, ← hpow]; ring
  have hexp_eps : Real.exp (-((1 / 280 : ℝ) / (M : ℝ))) ≤ (1 - 15 / (10 : ℝ) ^ 11) * (1 - 7 / (10 : ℝ) ^ 11) := by
    have hge := Real.add_one_le_exp ((1 / 280 : ℝ) / (M : ℝ))
    have hpos : 0 < 1 + (1 / 280 : ℝ) / (M : ℝ) := by norm_num [M]
    have hinv : Real.exp (-((1 / 280 : ℝ) / (M : ℝ))) ≤ (1 + (1 / 280 : ℝ) / (M : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (by linarith)
    have hnum : (1 + (1 / 280 : ℝ) / (M : ℝ))⁻¹ ≤ (1 - 15 / (10 : ℝ) ^ 11) * (1 - 7 / (10 : ℝ) ^ 11) := by
      norm_num [M]
    exact hinv.trans hnum
  have hdiv : Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ) - (1 / 280 : ℝ) / (M : ℝ)) ≤
      (((rowAnchor r >>> 69) * poly3 (t + 1) : ℕ) : ℝ) / ((2 ^ 61 : ℕ) : ℝ) := by
    rw [sub_eq_add_neg, Real.exp_add, le_div_iff₀ (by positivity)]
    have h2 : Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) * Real.exp (-((1 / 280 : ℝ) / (M : ℝ))) ≤
        Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) *
          ((1 - 15 / (10 : ℝ) ^ 11) * (1 - 7 / (10 : ℝ) ^ 11)) :=
      mul_le_mul_of_nonneg_left hexp_eps (Real.exp_pos _).le
    have h3 : (Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) * Real.exp (-((1 / 280 : ℝ) / (M : ℝ)))) * ((2 ^ 61 : ℕ) : ℝ) ≤
        ((2 ^ 61 : ℕ) : ℝ) * Real.exp (((r * R + t + 1 : ℕ) : ℝ) / (M : ℝ)) *
          ((1 - 15 / (10 : ℝ) ^ 11) * (1 - 7 / (10 : ℝ) ^ 11)) := by
      nlinarith [h2]
    exact h3.trans hprod
  exact lt_of_le_of_lt hdiv (sub_lt_iff_lt_add.mp h1)

theorem edge_step_mono {r : ℕ} (hr_lo : 1404 ≤ r) (hr_hi : r < 8999) :
    edge r (R - 1) ≤ edge (r + 1) 0 := by
  have h1 := edge_le_exp (r := r) (t := R - 1) (by omega) (by decide)
  have h2 := exp_le_edge_succ (r := r + 1) (t := 0) (by omega) (by omega) (by decide)
  have hlt : Real.exp (((r * R + (R - 1) + 1 : ℕ) : ℝ) / (M : ℝ)) <
      Real.exp ((((r + 1) * R + 0 + 1 : ℕ) : ℝ) / (M : ℝ) - (1 / 280 : ℝ) / (M : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    have hMpos : (0 : ℝ) < M := by norm_num [M]
    have heq : (r * R + (R - 1) + 1 : ℕ) = (r + 1) * R := by dsimp [R]; omega
    rw [heq]
    push_cast
    rw [← sub_div]
    apply div_lt_div_of_pos_right _ hMpos
    linarith
  have hnat : (edge r (R - 1) : ℝ) < (edge (r + 1) 0 : ℝ) + 1 := lt_of_le_of_lt h1 (lt_trans hlt h2)
  have : edge r (R - 1) < edge (r + 1) 0 + 1 := by exact_mod_cast hnat
  omega

theorem edge_1404_last : edge 1404 32767 = 52 := by decide +kernel
theorem edge_8341_last : edge 8341 32767 = 17144988487 := by decide +kernel
theorem edge_8342_last : edge 8342 32767 = 17193489129 := by decide +kernel

theorem rowAnchor_shr69_lt {r : ℕ} (hr : r ≤ 8342) : rowAnchor r >>> 69 < 2 ^ 61 := by
  have hA := (shr_bounds 69 (rowAnchor r)).2
  have hra := (rowAnchor_bounds (by omega : r < 16384)).2
  have hexp : Real.exp ((r : ℝ) / 354) ≤ Real.exp (8342 / 354 : ℝ) := by
    apply Real.exp_le_exp.mpr
    have : (r : ℝ) ≤ 8342 := by exact_mod_cast hr
    linarith
  have h8342 : Real.exp (8342 / 354 : ℝ) < (2 : ℝ) ^ 34 := by
    have hlt : (8342 / 354 : ℝ) < ((34 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; linarith only [Real.log_two_gt_d9]
    have h2 := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
  have hQ : (Q : ℝ) = ((2 ^ 69 : ℕ) : ℝ) * (2 : ℝ) ^ 27 := by norm_num [Q]
  have hltR : ((rowAnchor r >>> 69 : ℕ) : ℝ) < (2 : ℝ) ^ 61 := by
    have hdiv : (rowAnchor r : ℝ) / ((2 ^ 69 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) := by
      rw [div_le_iff₀ (by positivity)]
      have heq : (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) * ((2 ^ 69 : ℕ) : ℝ) = (Q : ℝ) * Real.exp ((r : ℝ) / 354) := by
        rw [hQ]; ring
      linarith
    have h2 : (2 : ℝ) ^ 27 * Real.exp ((r : ℝ) / 354) < (2 : ℝ) ^ 27 * (2 : ℝ) ^ 34 := by
      nlinarith [hexp, h8342]
    have hpow : (2 : ℝ) ^ 27 * (2 : ℝ) ^ 34 = (2 : ℝ) ^ 61 := by norm_num
    linarith [hA, hdiv, h2, hpow]
  exact_mod_cast hltR

end M847f.MicroAnchor

namespace M847f.MicroBins
open M847f.Const

open Finset M847f.MicroAnchor

def rawEdge (i : ℕ) : ℕ := edge (r0 + i / R) (i % R)
def edgeClamped (i : ℕ) : ℕ := min (rawEdge i) B
def prevEdge (i : ℕ) : ℕ := if i = 0 then 52 else edgeClamped (i - 1)

theorem rawEdge_mono {i j : ℕ} (hi : i ≤ j) (hj : j < lenB) : rawEdge i ≤ rawEdge j := by
  suffices hstep : ∀ k, k + 1 < lenB → rawEdge k ≤ rawEdge (k + 1) by
    induction hi with
    | refl => exact le_rfl
    | @step m hle ih => exact (ih (by omega)).trans (hstep m (by omega))
  intro k hk
  unfold rawEdge
  have hR : 0 < R := by decide
  by_cases hlast : k % R = R - 1
  · have hdiv : (k + 1) / R = k / R + 1 := by
      have := Nat.div_add_mod k R
      have : k + 1 = R * (k / R + 1) := by dsimp [R] at *; omega
      rw [this, Nat.mul_div_right _ hR]
    have hmod : (k + 1) % R = 0 := by
      have := Nat.div_add_mod k R
      have : k + 1 = R * (k / R + 1) := by dsimp [R] at *; omega
      rw [this, Nat.mul_mod_right]
    rw [hlast, hdiv, hmod, ← Nat.add_assoc]
    have hr_hi : r0 + k / R < 8999 := by
      have hk' : k < R * nRows := by
        have : lenB = R * nRows := by decide
        omega
      have hdiv_lt : k / R < nRows := (Nat.div_lt_iff_lt_mul hR).mpr hk'
      change 1405 + k / R < 8999
      change k / R < 6938 at hdiv_lt
      omega
    have hr_lo : 1404 ≤ r0 + k / R := Nat.le_trans (by decide : 1404 ≤ r0) (Nat.le_add_right r0 _)
    exact edge_step_mono hr_lo hr_hi
  · have hmod_lt : k % R + 1 < R := by have := Nat.mod_lt k hR; omega
    have hdiv : (k + 1) / R = k / R := by
      have := Nat.div_add_mod k R
      have heq : k + 1 = R * (k / R) + (k % R + 1) := by omega
      rw [heq, Nat.mul_add_div hR, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    have hmod : (k + 1) % R = k % R + 1 := by
      have := Nat.div_add_mod k R
      have heq : k + 1 = R * (k / R) + (k % R + 1) := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    rw [hdiv, hmod]
    unfold edge
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (poly3_mono (by omega)))

theorem edgeClamped_mono {i j : ℕ} (hi : i ≤ j) (hj : j < lenB) : edgeClamped i ≤ edgeClamped j :=
  min_le_min (rawEdge_mono hi hj) le_rfl

theorem edgeClamped_last : edgeClamped (lenB - 1) = B := by
  unfold edgeClamped rawEdge
  have h1 : r0 + (lenB - 1) / R = 8342 := by decide
  have h2 : (lenB - 1) % R = 32767 := by decide
  rw [h1, h2, edge_8342_last]
  decide

theorem prevEdge_le_edgeClamped {i : ℕ} (hi : i < lenB) : prevEdge i ≤ edgeClamped i := by
  unfold prevEdge
  split_ifs with h0
  · subst h0
    have hraw : 52 ≤ rawEdge 0 := by
      unfold rawEdge
      rw [show r0 + 0 / R = 1405 by decide, show 0 % R = 0 by decide]
      have hstep := edge_step_mono (r := 1404) (by decide) (by decide)
      have hR1 : R - 1 = 32767 := by decide
      rw [hR1, edge_1404_last] at hstep
      exact hstep
    exact le_min hraw (by decide)
  · exact edgeClamped_mono (by omega) hi

/-- Assigns each `n` (`53 ≤ n ≤ B`) to the unique bin `i < lenB` with `prevEdge i < n ≤ edgeClamped i`. -/
noncomputable def bin (n : ℕ) : ℕ :=
  if h : ∃ i, i < lenB ∧ n ≤ edgeClamped i then Nat.find h else 0

theorem bin_spec {n : ℕ} (h53 : 53 ≤ n) (hnB : n ≤ B) :
    bin n < lenB ∧ prevEdge (bin n) < n ∧ n ≤ edgeClamped (bin n) := by
  have hex : ∃ i, i < lenB ∧ n ≤ edgeClamped i :=
    ⟨lenB - 1, by decide, by rw [edgeClamped_last]; exact hnB⟩
  have hbin : bin n = Nat.find hex := dite_eq_left hex
  rw [hbin]
  have hf := Nat.find_spec hex
  refine ⟨hf.1, ?_, hf.2⟩
  unfold prevEdge
  split_ifs with h0
  · omega
  · by_contra hle
    have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hmin := Nat.find_min hex hlt
    exact hmin ⟨by omega, by omega⟩

theorem bin_eq_iff {n i : ℕ} (h53 : 53 ≤ n) (hnB : n ≤ B) (hi : i < lenB) :
    bin n = i ↔ prevEdge i < n ∧ n ≤ edgeClamped i := by
  have hs := bin_spec h53 hnB
  constructor
  · rintro rfl; exact ⟨hs.2.1, hs.2.2⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : edgeClamped (bin n) ≤ edgeClamped (i - 1) := edgeClamped_mono (by omega) (by omega)
      have hp : prevEdge i = edgeClamped (i - 1) := by unfold prevEdge; split_ifs <;> omega
      omega
    · have hm : edgeClamped i ≤ edgeClamped (bin n - 1) := edgeClamped_mono (by omega) (by omega)
      have hp : prevEdge (bin n) = edgeClamped (bin n - 1) := by unfold prevEdge; split_ifs <;> omega
      omega

theorem log_bounds_bin {n : ℕ} (h53 : 53 ≤ n) (hnB : n ≤ B) :
    (((off + bin n : ℕ) : ℝ) - (1 / 280 : ℝ)) / (M : ℝ) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ ((off + bin n + 1 : ℕ) : ℝ) / (M : ℝ) := by
  have hs := bin_spec h53 hnB
  have hn_pos : (0 : ℝ) < n := by positivity
  generalize hi_def : bin n = i at hs ⊢
  have hR : 0 < R := by decide
  have hi_eq : (r0 + i / R) * R + i % R + 1 = off + i + 1 := by
    have hdm := Nat.div_add_mod i R
    have hoff : off = r0 * R := rfl
    rw [hoff, Nat.add_mul, Nat.mul_comm (i / R) R]
    omega
  constructor
  · have hprev_raw : prevEdge i < B := by omega
    have hgt : Real.exp ((((off + i : ℕ) : ℝ) - (1 / 280 : ℝ)) / (M : ℝ)) < (n : ℝ) := by
      have hn_ge : (prevEdge i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show prevEdge i + 1 ≤ n by omega)
      by_cases h0 : i = 0
      · have hpe : prevEdge i = edge 1404 32767 := by simp [prevEdge, h0, edge_1404_last]
        rw [hpe] at hn_ge
        have hexp := exp_le_edge_succ (r := 1404) (t := 32767) (by decide) (by decide) (by decide)
        have hidx : (1404 * R + 32767 + 1 : ℕ) = off + i := by rw [h0]; decide
        rw [hidx, ← sub_div] at hexp
        exact lt_of_lt_of_le hexp hn_ge
      · have hpe : prevEdge i = rawEdge (i - 1) := by
          have : prevEdge i = edgeClamped (i - 1) := by unfold prevEdge; simp [h0]
          rw [this] at hprev_raw ⊢
          unfold edgeClamped at hprev_raw ⊢
          rcases le_total (rawEdge (i - 1)) B with hle | hge
          · exact min_eq_left hle
          · rw [min_eq_right hge] at hprev_raw
            exact absurd hprev_raw (lt_irrefl _)
        rw [hpe] at hn_ge
        unfold rawEdge at hn_ge
        have hdiv_lt : (i - 1) / R < nRows := by
          have hlt : i - 1 < R * nRows := by
            have : lenB = R * nRows := by decide
            omega
          exact (Nat.div_lt_iff_lt_mul hR).mpr hlt
        have hr_hi : r0 + (i - 1) / R < 9000 := by
          change 1405 + (i - 1) / R < 9000
          change (i - 1) / R < 6938 at hdiv_lt
          omega
        have hr_lo : 1404 ≤ r0 + (i - 1) / R := Nat.le_trans (by decide : 1404 ≤ r0) (Nat.le_add_right r0 _)
        have hexp := exp_le_edge_succ (r := r0 + (i - 1) / R) (t := (i - 1) % R)
          hr_lo hr_hi (Nat.mod_lt _ hR)
        have hidx : ((r0 + (i - 1) / R) * R + (i - 1) % R + 1 : ℕ) = off + i := by
          have hdm := Nat.div_add_mod (i - 1) R
          have hoff : off = r0 * R := rfl
          rw [hoff, Nat.add_mul, Nat.mul_comm ((i - 1) / R) R]
          omega
        rw [hidx, ← sub_div] at hexp
        exact lt_of_lt_of_le hexp hn_ge
    exact ((Real.lt_log_iff_exp_lt hn_pos).mpr hgt).le
  · have hle_raw : (n : ℝ) ≤ (rawEdge i : ℝ) := by
      have : n ≤ rawEdge i := hs.2.2.trans (min_le_left _ _)
      exact_mod_cast this
    have hdiv_lt : i / R < nRows := by
      have hlt : i < R * nRows := by
        have : lenB = R * nRows := by decide
        omega
      exact (Nat.div_lt_iff_lt_mul hR).mpr hlt
    have hr_hi : r0 + i / R < 16384 := by
      change 1405 + i / R < 16384
      change i / R < 6938 at hdiv_lt
      omega
    have hexp := edge_le_exp (r := r0 + i / R) (t := i % R) hr_hi (Nat.mod_lt _ hR)
    rw [hi_eq] at hexp
    exact (Real.log_le_iff_le_exp hn_pos).mpr (hle_raw.trans hexp)

end M847f.MicroBins

end



-- ==================== m847f_exp_bracket.lean ====================

noncomputable section

namespace M847f.GridHelpers
open M847f.Const

open Finset


def poly3Half (t : ℕ) : ℕ :=
  let s := 2 * t + 1
  (((1 : ℕ) <<< 35) * (48 * M ^ 3 + 24 * M ^ 2 * s + 6 * M * s ^ 2 + s ^ 3)) / (48 * M ^ 3)

def expHalfBracketWith (rowAnchor : ℕ → ℕ) (j : ℕ) : ℕ × ℕ :=
  let r := j / R
  let t := j % R
  let A := rowAnchor r >>> 52
  let P := poly3Half t
  let lo := (A * P) >>> 79
  (lo, lo + (lo >>> 32) + 3)

private theorem nat_div_lower {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) (b := b) hb
    linarith
  have hltR : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
  exact hltR

private theorem shr_bounds (k a : ℕ) :
    (a : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 < ((a >>> k : ℕ) : ℝ) ∧
    ((a >>> k : ℕ) : ℝ) ≤ (a : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  exact ⟨nat_div_lower (a := a) hp, Nat.cast_div_le⟩

theorem poly3Half_bounds {t : ℕ} (ht : t < R) :
    Real.exp (((2 * t + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) * (1 - 1 / (2 : ℝ) ^ 33) ≤
      (poly3Half t : ℝ) / (2 : ℝ) ^ 35 ∧
    (poly3Half t : ℝ) / (2 : ℝ) ^ 35 ≤
      Real.exp (((2 * t + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by
  let s : ℕ := 2 * t + 1
  let u : ℝ := (s : ℝ) / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 354 := by
    dsimp [u, s]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have htR : (2 * t + 1 : ℝ) ≤ 2 * (R : ℝ) := by
      have : 2 * t + 1 ≤ 2 * R := by omega
      exact_mod_cast this
    have hRM : (R : ℝ) * 354 = (M : ℝ) := by norm_num [R, M]
    push_cast; linarith
  have hP_eq :
      (48 * (M : ℝ) ^ 3 + 24 * (M : ℝ) ^ 2 * (s : ℝ) + 6 * (M : ℝ) * (s : ℝ) ^ 2 + (s : ℝ) ^ 3) /
        (48 * (M : ℝ) ^ 3) = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    dsimp [u]; field_simp [hMpos.ne']; ring
  have hden_pos : 0 < 48 * M ^ 3 := by decide
  have h35 : (((1 : ℕ) <<< 35 : ℕ) : ℝ) = (2 : ℝ) ^ 35 := by norm_num
  have hdiv_hi : (poly3Half t : ℝ) ≤ (2 : ℝ) ^ 35 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
    unfold poly3Half
    have h1 : (((((1 : ℕ) <<< 35) * (48 * M ^ 3 + 24 * M ^ 2 * s + 6 * M * s ^ 2 + s ^ 3)) / (48 * M ^ 3) : ℕ) : ℝ) ≤
        ((((1 : ℕ) <<< 35) * (48 * M ^ 3 + 24 * M ^ 2 * s + 6 * M * s ^ 2 + s ^ 3) : ℕ) : ℝ) / ((48 * M ^ 3 : ℕ) : ℝ) :=
      Nat.cast_div_le
    rw [Nat.cast_mul, h35] at h1
    push_cast at h1
    rw [mul_div_assoc, hP_eq] at h1
    exact h1
  have hdiv_lo : (2 : ℝ) ^ 35 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - 1 < (poly3Half t : ℝ) := by
    unfold poly3Half
    have h1 := nat_div_lower (a := ((1 : ℕ) <<< 35) * (48 * M ^ 3 + 24 * M ^ 2 * s + 6 * M * s ^ 2 + s ^ 3)) hden_pos
    rw [Nat.cast_mul, h35] at h1
    push_cast at h1
    rw [mul_div_assoc, hP_eq] at h1
    exact h1
  have hsum4 : ∑ k ∈ range 4, u ^ k / (k.factorial : ℝ) = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hexp_lo : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    rw [← hsum4]; exact Real.sum_le_exp_of_nonneg hu0 4
  have hbd := Real.exp_bound (x := u) (n := 4)
    (by rw [abs_of_nonneg hu0]; linarith) (by decide : 0 < 4)
  have hexp_hi : Real.exp u ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96 : ℝ) := by
    rw [hsum4, abs_of_nonneg hu0] at hbd
    have h596 : ((Nat.succ 4 : ℕ) : ℝ) / ((4).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
    rw [h596] at hbd
    linarith [(abs_sub_le_iff.mp hbd).1]
  have hu4 : u ^ 4 * (5 / 96 : ℝ) ≤ (1 / 354 : ℝ) ^ 4 * (5 / 96 : ℝ) := by
    have hp := pow_le_pow_left₀ hu0 hu1 4
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu0
  constructor
  · have h235 : (0 : ℝ) < (2 : ℝ) ^ 35 := by positivity
    have hlo' : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - 1 / (2 : ℝ) ^ 35 < (poly3Half t : ℝ) / (2 : ℝ) ^ 35 := by
      rw [lt_div_iff₀ h235]; field_simp [h235.ne']; linarith
    have hrem : (1 / 354 : ℝ) ^ 4 * (5 / 96 : ℝ) + 1 / (2 : ℝ) ^ 35 ≤ 1 / (2 : ℝ) ^ 33 := by norm_num
    nlinarith [hexp_hi, hu4, hlo', hrem, hexp_ge1]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 35)]
    nlinarith [hdiv_hi, hexp_lo]

theorem expHalfBracketWith_spec
    (rowAnchor : ℕ → ℕ)
    (hanchor : ∀ (r : ℕ), r < 16384 →
      (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - ((2 * r : ℕ) : ℝ) / (Q : ℝ)) ≤ (rowAnchor r : ℝ) ∧
      (rowAnchor r : ℝ) ≤ (Q : ℝ) * Real.exp ((r : ℝ) / 354))
    {j : ℕ} (hj : j / R < 16384) :
    let b := expHalfBracketWith rowAnchor j
    (b.1 : ℝ) ≤ Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) ∧
    Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) ≤ (b.2 : ℝ) := by
  dsimp only [expHalfBracketWith]
  let r := j / R
  let t := j % R
  have ht : t < R := Nat.mod_lt j (by decide)
  have hra := hanchor r hj
  have hp := poly3Half_bounds ht
  have hA := shr_bounds 52 (rowAnchor r)
  have hlo_s := shr_bounds 79 ((rowAnchor r >>> 52) * poly3Half t)
  have hQ : (Q : ℝ) = ((2 ^ 52 : ℕ) : ℝ) * ((2 ^ 44 : ℕ) : ℝ) := by norm_num [Q]
  have hexp_eq : Real.exp ((r : ℝ) / 354) * Real.exp (((2 * t + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) =
      Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    have hMR : (M : ℝ) = 354 * (R : ℝ) := by norm_num [M, R]
    have hdm : (r : ℝ) * (R : ℝ) + (t : ℝ) = (j : ℝ) := by
      have := Nat.div_add_mod j R
      have : r * R + t = j := by dsimp [r, t]; linarith
      exact_mod_cast this
    have hRne : (R : ℝ) ≠ 0 := by norm_num [R]
    have hMne : (M : ℝ) ≠ 0 := by norm_num [M]
    push_cast; rw [hMR]; field_simp [hRne, hMne]; linarith [hdm]
  have hpow79 : ((2 ^ 44 : ℕ) : ℝ) * (2 : ℝ) ^ 35 = ((2 ^ 79 : ℕ) : ℝ) := by norm_num
  constructor
  · have hA_le : ((rowAnchor r >>> 52 : ℕ) : ℝ) ≤ ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) := by
      have hdiv : (rowAnchor r : ℝ) / ((2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) := by
        rw [div_le_iff₀ (by positivity)]
        have : ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * ((2 ^ 52 : ℕ) : ℝ) = (Q : ℝ) * Real.exp ((r : ℝ) / 354) := by
          rw [hQ]; ring
        linarith [hra.2]
      exact hA.2.trans hdiv
    have hp_le : (poly3Half t : ℝ) ≤ (2 : ℝ) ^ 35 * Real.exp (((2 * t + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by
      rw [div_le_iff₀ (by positivity)] at hp
      linarith [hp.2]
    have hprod : (((rowAnchor r >>> 52) * poly3Half t : ℕ) : ℝ) ≤
        ((2 ^ 79 : ℕ) : ℝ) * Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hA_le hp_le (by positivity) (by positivity)
      refine hm.trans (le_of_eq ?_)
      rw [← hexp_eq, ← hpow79]; ring
    have hdiv : (((rowAnchor r >>> 52) * poly3Half t : ℕ) : ℝ) / ((2 ^ 79 : ℕ) : ℝ) ≤
        Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact hlo_s.2.trans hdiv
  · -- Lower bound on lo -> upper bound on exp!
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((r : ℝ) / 354) := Real.one_le_exp (by positivity)
    have h2r : ((2 * r : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / ((2 ^ 44 : ℕ) : ℝ) := by
      have hr_le : ((2 * r : ℕ) : ℝ) ≤ 32768 := by exact_mod_cast (show 2 * r ≤ 32768 by omega)
      have hQge : (Q : ℝ) ≥ 32768 * ((2 ^ 44 : ℕ) : ℝ) := by norm_num [Q]
      rw [div_le_div_iff₀ (by norm_num [Q]) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ ((2 ^ 44 : ℕ) : ℝ) by positivity]
    have hA_lo : ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) ≤
        ((rowAnchor r >>> 52 : ℕ) : ℝ) := by
      have h1 : (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 44 : ℕ) : ℝ)) ≤ (rowAnchor r : ℝ) := by
        have := mul_le_mul_of_nonneg_left (show 1 - 1 / ((2 ^ 44 : ℕ) : ℝ) ≤ 1 - ((2 * r : ℕ) : ℝ) / (Q : ℝ) by linarith)
          (show 0 ≤ (Q : ℝ) * Real.exp ((r : ℝ) / 354) by positivity)
        exact this.trans hra.1
      have hdiv : ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 44 : ℕ) : ℝ)) ≤
          (rowAnchor r : ℝ) / ((2 ^ 52 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 44 : ℕ) : ℝ)) * ((2 ^ 52 : ℕ) : ℝ) =
            (Q : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 44 : ℕ) : ℝ)) := by rw [hQ]; ring
        linarith
      have hsub1 : (1 : ℝ) ≤ ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 / ((2 ^ 44 : ℕ) : ℝ)) := by
        have : ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 / ((2 ^ 44 : ℕ) : ℝ)) = Real.exp ((r : ℝ) / 354) := by
          field_simp
        linarith
      have hhalf : ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) =
          ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 - 1 / ((2 ^ 44 : ℕ) : ℝ)) -
          ((2 ^ 44 : ℕ) : ℝ) * Real.exp ((r : ℝ) / 354) * (1 / ((2 ^ 44 : ℕ) : ℝ)) := by
        have h44 : ((2 ^ 44 : ℕ) : ℝ) = 2 * ((2 ^ 43 : ℕ) : ℝ) := by norm_num
        rw [h44]; field_simp; ring
      linarith [hA.1, hdiv, hsub1, hhalf]
    have hp_lo : (2 : ℝ) ^ 35 * Real.exp (((2 * t + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) * (1 - 1 / (2 : ℝ) ^ 33) ≤
        (poly3Half t : ℝ) := by
      have h235 : (0 : ℝ) < (2 : ℝ) ^ 35 := by positivity
      have := (le_div_iff₀ h235).mp hp.1
      linarith
    have hprod_lo : ((2 ^ 79 : ℕ) : ℝ) * Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) *
        ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) ≤
        (((rowAnchor r >>> 52) * poly3Half t : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hA_lo hp_lo (by positivity) (by positivity)
      refine le_trans (le_of_eq ?_) hm
      rw [← hexp_eq, ← hpow79]; ring
    set lo := ((rowAnchor r >>> 52) * poly3Half t) >>> 79
    have hlo_ge : Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) *
        ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) - 1 < (lo : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hprod_lo (show (0 : ℝ) ≤ ((2 ^ 79 : ℕ) : ℝ) by positivity)
      have hsimp : ((2 ^ 79 : ℕ) : ℝ) * Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) *
          ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) / ((2 ^ 79 : ℕ) : ℝ) =
          Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) * ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) := by
        have hpos : ((2 ^ 79 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      calc Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) *
              ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) - 1
          = ((2 ^ 79 : ℕ) : ℝ) * Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) *
              ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) / ((2 ^ 79 : ℕ) : ℝ) - 1 := by rw [hsimp]
        _ ≤ (((rowAnchor r >>> 52) * poly3Half t : ℕ) : ℝ) / ((2 ^ 79 : ℕ) : ℝ) - 1 := sub_le_sub_right hdiv 1
        _ < (lo : ℝ) := hlo_s.1
    have hinv : (1 : ℝ) ≤ ((1 - 1 / ((2 ^ 43 : ℕ) : ℝ)) * (1 - 1 / (2 : ℝ) ^ 33)) * (1 + 1 / ((2 ^ 32 : ℕ) : ℝ)) := by
      norm_num
    have hE_le : Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ)) ≤ ((lo : ℝ) + 1) * (1 + 1 / ((2 ^ 32 : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hlo_ge.le (show (0 : ℝ) ≤ 1 + 1 / ((2 ^ 32 : ℕ) : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (((j : ℝ) + 1 / 2) / (M : ℝ))).le
      linarith
    have hshr32 := (shr_bounds 32 lo).1
    push_cast
    linarith [hE_le, hshr32, show (1 : ℝ) / ((2 ^ 32 : ℕ) : ℝ) ≤ 1 by norm_num]


theorem conv_congr_lt {N : ℕ} {f1 f2 g1 g2 : ℕ → ℕ}
    (hf : ∀ i < N, f1 i = f2 i) (hg : ∀ i < N, g1 i = g2 i) :
    ∀ i < N, conv f1 g1 i = conv f2 g2 i := by
  intro i hi
  unfold conv
  apply Finset.sum_congr rfl
  intro v hv
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  rw [hf v.1 (by omega), hg v.2 (by omega)]

end M847f.GridHelpers

end



-- ==================== m847f_tile_bound.lean ====================

noncomputable section

namespace M847f.TileBound
open M847f.Const Finset

theorem le_cdiv_real {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  unfold cdiv
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    omega
  exact_mod_cast h

theorem int_ediv_le_real (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((a / (b : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h : (a / (b : ℤ)) * (b : ℤ) ≤ a := by
    have hmod := Int.emod_nonneg a (show (b : ℤ) ≠ 0 by omega)
    have hdiv := Int.mul_ediv_add_emod a (b : ℤ)
    rw [mul_comm] at hdiv
    linarith
  exact_mod_cast h

theorem real_le_int_cdiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + ((b - 1 : ℕ) : ℤ)) / (b : ℤ) : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have h : a ≤ ((a + ((b - 1 : ℕ) : ℤ)) / (b : ℤ)) * (b : ℤ) := by
    have hmod := Int.emod_lt_of_pos (a + ((b - 1 : ℕ) : ℤ)) hbZ
    have hdiv := Int.mul_ediv_add_emod (a + ((b - 1 : ℕ) : ℤ)) (b : ℤ)
    have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    rw [hb1] at hmod hdiv ⊢
    rw [mul_comm] at hdiv
    linarith
  exact_mod_cast h

private theorem exp_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hbd := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by decide)
  have hsum : ∑ k ∈ range 3, t ^ k / (k.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg ht0] at hbd
  have hrem : t ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ)) ≤ t ^ 2 / 2 := by
    have h1 : ((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ) = 2 / 9 := by norm_num [Nat.factorial]
    rw [h1]; nlinarith [sq_nonneg t]
  linarith [(abs_sub_le_iff.mp hbd).1, hrem]

private theorem exp_le_secant {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T ≤ 1 / 100) :
    Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := by
  have hbd := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by decide)
  have hsum : ∑ k ∈ range 3, t ^ k / (k.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg ht0] at hbd
  have h1 : ((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ) = 2 / 9 := by norm_num [Nat.factorial]
  have h2 : t ^ 2 ≤ T * t := by nlinarith
  have h3 : t ^ 3 ≤ T ^ 2 * t := by
    have : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 htT 2
    nlinarith
  have h4 : (2 / 9 : ℝ) * t ^ 3 ≤ (1 / 4 : ℝ) * T ^ 2 * t := by nlinarith [show 0 ≤ t ^ 3 by positivity]
  rw [h1] at hbd
  linarith [(abs_sub_le_iff.mp hbd).1, h2, h4]

private theorem exp_ge_midpoint {t T : ℝ} (hT0 : 0 ≤ T) :
    (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := by
  have hsum : ∑ k ∈ range 3, (T / 2) ^ k / (k.factorial : ℝ) = 1 + T / 2 + T ^ 2 / 8 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  have h1 : 1 + T / 2 + T ^ 2 / 8 ≤ Real.exp (T / 2) := by
    rw [← hsum]; exact Real.sum_le_exp_of_nonneg (by linarith) 3
  have h2 : 1 - T / 2 + t ≤ Real.exp (t - T / 2) := by
    have := Real.add_one_le_exp (t - T / 2); linarith
  have hexp : Real.exp t = Real.exp (T / 2) * Real.exp (t - T / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  by_cases hneg : 0 ≤ 1 - T / 2 + t
  · exact mul_le_mul h1 h2 hneg (Real.exp_pos _).le
  · have hlhs : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hneg)
    exact hlhs.trans (by positivity)

-- ---- Upper-bound tile affine minorant for x_prev * (1 + 1 / (10080 * log x_prev)) ----
def tileAffineBoundsUp (j0 K X0_lo X0_hi H_hi : ℕ) (M_int L_lo : ℤ)
    (A_int AL_lo wcB logBLo56 : ℕ) : ℤ × ℤ :=
  let km := K - 1
  let L_end_num := 2 * j0 + 1 + 4 * km
  -- 1. +(1 + 1 / (10080 * log x_prev)) * x_prev >= ((5040*L_end + M) / (5040*L_end)) * x_prev
  let rateUp := 5040 * L_end_num + M
  let poly1 := (M - 2) * (2 * M ^ 2 + 2 * M * km + km ^ 2)
  let den1 := 12 * L_end_num * M ^ 3
  let c1_const : ℤ :=
    (((rateUp * X0_lo * poly1 * (M - km)) / den1 : ℕ) : ℤ) - ((840 * M * 2 : ℕ) : ℤ)
  let c1_slope : ℤ := (((rateUp * X0_lo * poly1 * 2) / den1 : ℕ) : ℤ)
  -- 3. -alpha47 * H_hi * x_cur * (log x_cur - 1)
  let L0_num := 2 * j0 + 1 - 2 * M
  let den3_c := 11573306655157 * Q56 * 2
  let c3_const : ℤ := -((cdiv (840 * 1605264998400 * H_hi * X0_hi * L0_num) den3_c : ℕ) : ℤ)
  let num3_s := L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2)
  let den3_s := 11573306655157 * Q56 * M ^ 3
  let c3_slope : ℤ := -((cdiv (840 * 1605264998400 * H_hi * X0_hi * num3_s) den3_s : ℕ) : ℤ)
  -- 4. -alpha47 * B * M_int + wcB * L_lo
  let c4_const : ℤ :=
    (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) / (11573306655157 : ℤ) +
    (((840 * M * wcB : ℕ) : ℤ) * L_lo) / (Q56 : ℤ)
  -- 5. -err47 * ((2 * log x_cur - log B) * A_int - AL_lo) - 12 * log x_cur
  let c5_pos : ℤ := ((cdiv (840 * 34816 * L_end_num * A_int) 25 + 420 * 15 * L_end_num : ℕ) : ℤ)
  let c5_neg : ℤ := (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℤ)
  let c5_const : ℤ := c5_neg - c5_pos
  (c1_const + c3_const + c4_const + c5_const, c1_slope + c3_slope)

set_option maxHeartbeats 800000 in
theorem tileAffineBoundsUp_spec
    {j0 K X0_lo X0_hi H_hi : ℕ} {M_int L_lo : ℤ} {A_int AL_lo wcB logBLo56 : ℕ}
    {H_r M_r L_r A_r AL_r : ℝ}
    (hj0 : 2 * M ≤ 2 * j0 + 1)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hH_nn : 0 ≤ H_r) (hH : H_r ≤ (H_hi : ℝ) / (Q56 : ℝ))
    (hM : M_r = (M_int : ℝ))
    (hL : (L_lo : ℝ) / (Q56 : ℝ) ≤ L_r)
    (hA : A_r = (A_int : ℝ))
    (hAL : (AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_r)
    (hlogB : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ))
    (u : ℕ) (hu : u < K)
    {x_cur x_prev : ℕ}
    (hcur_le : (x_cur : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)))
    (hcur_pos : 0 < x_cur)
    (hprev_gt1 : 1 < x_prev)
    (hprev_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) - 1 ≤ (x_prev : ℝ))
    (hprev_le : (x_prev : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ))) :
    let ab := tileAffineBoundsUp j0 K X0_lo X0_hi H_hi M_int L_lo A_int AL_lo wcB logBLo56
    (ab.1 : ℝ) + (ab.2 : ℝ) * (u : ℝ) ≤
      (840 * M : ℝ) * (
        ((x_prev : ℝ) + (x_prev : ℝ) / ((10080 : ℝ) * Real.log (x_prev : ℝ)))
        - alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r
        - alpha47 * (B : ℝ) * M_r
        + (wcB : ℝ) * L_r
        - err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)
        - 15 * Real.log (x_cur : ℝ)) := by
  let km := K - 1
  let E0 := Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ))
  let t : ℝ := (2 * (u : ℝ)) / (M : ℝ)
  let T : ℝ := (2 * (km : ℝ)) / (M : ℝ)
  let L_end_num : ℕ := 2 * j0 + 1 + 4 * km
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hQ56pos : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hkm_lt : km < 1024 := by dsimp [km]; omega
  have hu_le : u ≤ km := by dsimp [km]; omega
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    dsimp [t, T]
    apply div_le_div_of_nonneg_right _ hMpos.le
    have : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
    linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT_small : T ≤ 1 / 100 := by
    dsimp [T]
    have hkmR : (km : ℝ) ≤ 1024 := by exact_mod_cast (show km ≤ 1024 by omega)
    have hMval : (M : ℝ) = 11599872 := by norm_num [M]
    rw [hMval]; linarith
  have hLend_pos : (0 : ℝ) < (L_end_num : ℝ) := by dsimp [L_end_num]; positivity
  have hLend_ge : (2 * M : ℕ) ≤ L_end_num := by dsimp [L_end_num]; omega
  have hexp_cur : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) = E0 * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_prev : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) =
      E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hlog_cur : Real.log (x_cur : ℝ) ≤ ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
    have hxpos : (0 : ℝ) < x_cur := by exact_mod_cast hcur_pos
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hcur_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    linarith
  have hlog_end : Real.log (x_cur : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
    have : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
    linarith [hlog_cur, htT]
  have hlog_prev_pos : 0 < Real.log (x_prev : ℝ) := Real.log_pos (by exact_mod_cast hprev_gt1)
  have hlog_prev_le : Real.log (x_prev : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
    have hxpos : (0 : ℝ) < x_prev := by exact_mod_cast (lt_trans Nat.zero_lt_one hprev_gt1)
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hprev_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    have h3 : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
    linarith [htT]
  have hrate_le : (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) ≤
      1 + 1 / ((10080 : ℝ) * Real.log (x_prev : ℝ)) := by
    have hinv : (M : ℝ) / (5040 * (L_end_num : ℝ)) ≤ 1 / ((10080 : ℝ) * Real.log (x_prev : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_prev_le (by norm_num : (0 : ℝ) ≤ 10080 * (M : ℝ))
      have h2 : 10080 * (M : ℝ) * ((L_end_num : ℝ) / (2 * (M : ℝ))) = 5040 * (L_end_num : ℝ) := by
        field_simp [hMpos.ne']; ring
      linarith
    linarith
  have hrate_le2 : 1 + (M : ℝ) / (5040 * (L_end_num : ℝ)) ≤ 2 := by
    have h1 : (M : ℝ) ≤ 5040 * (L_end_num : ℝ) := by
      have : (2 * M : ℝ) ≤ (L_end_num : ℝ) := by exact_mod_cast hLend_ge
      linarith
    have h2 : (M : ℝ) / (5040 * (L_end_num : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  -- Term 1
  have hterm1 :
      let rateUp := 5040 * L_end_num + M
      let poly1 := (M - 2) * (2 * M ^ 2 + 2 * M * km + km ^ 2)
      let den1 := 12 * L_end_num * M ^ 3
      ((((rateUp * X0_lo * poly1 * (M - km)) / den1 : ℕ) : ℝ) - ((840 * M * 2 : ℕ) : ℝ)) +
        (((rateUp * X0_lo * poly1 * 2) / den1 : ℕ) : ℝ) * (u : ℝ) ≤
      (840 * M : ℝ) * ((x_prev : ℝ) + (x_prev : ℝ) / ((10080 : ℝ) * Real.log (x_prev : ℝ))) := by
    dsimp only
    let rateUp := 5040 * L_end_num + M
    let poly1 := (M - 2) * (2 * M ^ 2 + 2 * M * km + km ^ 2)
    let den1 := 12 * L_end_num * M ^ 3
    have h1 : (((rateUp * X0_lo * poly1 * (M - km)) / den1 : ℕ) : ℝ) ≤
        ((rateUp * X0_lo * poly1 * (M - km) : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) := Nat.cast_div_le
    have h2 : (((rateUp * X0_lo * poly1 * 2) / den1 : ℕ) : ℝ) ≤
        ((rateUp * X0_lo * poly1 * 2 : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) := Nat.cast_div_le
    have hM2 : 2 ≤ M := by decide
    have hMkm : km ≤ M := by dsimp [M]; omega
    have hcomb :
        ((rateUp * X0_lo * poly1 * (M - km) : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) +
        ((rateUp * X0_lo * poly1 * 2 : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) * (u : ℝ) =
        (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) * (X0_lo : ℝ) *
          (1 - 2 / (M : ℝ)) * (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
      dsimp [rateUp, poly1, den1, T, t]
      push_cast [Nat.cast_sub hM2, Nat.cast_sub hMkm]
      field_simp [hMpos.ne', hLend_pos.ne']
      ring
    have hexp_m2 : 1 - 2 / (M : ℝ) ≤ Real.exp (-(2 : ℝ) / (M : ℝ)) := by
      have h := Real.add_one_le_exp (-(2 : ℝ) / (M : ℝ))
      have heq : -(2 : ℝ) / (M : ℝ) + 1 = 1 - 2 / (M : ℝ) := by ring
      linarith
    have hexp_mid : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := exp_ge_midpoint hT0
    have hprod_ge : (X0_lo : ℝ) * (1 - 2 / (M : ℝ)) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) ≤
        E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t := by
      have h1m2 : 0 ≤ 1 - 2 / (M : ℝ) := by norm_num [M]
      have hmid_nn : 0 ≤ (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
        have : 0 ≤ 1 - T / 2 + t := by linarith
        positivity
      have ha : (X0_lo : ℝ) * (1 - 2 / (M : ℝ)) ≤ E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) :=
        mul_le_mul hX_lo hexp_m2 h1m2 (Real.exp_pos _).le
      exact mul_le_mul ha hexp_mid hmid_nn (by positivity)
    have hcoeff : (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) ≤ ((840 * M * 2 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hMpos, hrate_le2]
    rw [hexp_prev] at hprev_ge
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have h2u := mul_le_mul_of_nonneg_right h2 hu_nn
    have hlin := mul_le_mul_of_nonneg_left hprod_ge
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) by positivity)
    have hprev_mul := mul_le_mul_of_nonneg_left hprev_ge
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) by positivity)
    have hprev_rate : (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) * (x_prev : ℝ) ≤
        (840 * M : ℝ) * ((x_prev : ℝ) + (x_prev : ℝ) / ((10080 : ℝ) * Real.log (x_prev : ℝ))) := by
      have hx_eq : (x_prev : ℝ) + (x_prev : ℝ) / ((10080 : ℝ) * Real.log (x_prev : ℝ)) =
          (1 + 1 / ((10080 : ℝ) * Real.log (x_prev : ℝ))) * (x_prev : ℝ) := by ring
      rw [hx_eq]
      have hm := mul_le_mul_of_nonneg_right hrate_le (by positivity : (0 : ℝ) ≤ (x_prev : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (840 * M : ℝ))
      linarith
    have hassoc : (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) * (X0_lo : ℝ) *
        (1 - 2 / (M : ℝ)) * (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) =
        (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) *
          ((X0_lo : ℝ) * (1 - 2 / (M : ℝ)) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t))) := by ring
    have hmul_sub : (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) *
        (E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t - 1) =
        (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) *
          (E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t) -
        (840 * M : ℝ) * (1 + (M : ℝ) / (5040 * (L_end_num : ℝ))) := by ring
    linarith [h1, h2u, hcomb, hassoc, hlin, hprev_mul, hmul_sub, hprev_rate, hcoeff]
  -- Term 3
  have hterm3 :
      let L0_num := 2 * j0 + 1 - 2 * M;
      let den3_c := 11573306655157 * Q56 * 2;
      let num3_s := L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2);
      let den3_s := 11573306655157 * Q56 * M ^ 3;
      -((cdiv (840 * 1605264998400 * H_hi * X0_hi * L0_num) den3_c : ℕ) : ℝ) +
        (-((cdiv (840 * 1605264998400 * H_hi * X0_hi * num3_s) den3_s : ℕ) : ℝ)) * (u : ℝ) ≤
      (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) := by
    dsimp only
    let L0_num := 2 * j0 + 1 - 2 * M
    have hL0_eq : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) - 1 = (L0_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [L0_num]; rw [Nat.cast_sub hj0]; push_cast; field_simp [hMpos.ne']
    have hlog1 : Real.log (x_cur : ℝ) - 1 ≤ (L0_num : ℝ) / (2 * (M : ℝ)) + t := by linarith
    have hexpt_sec : Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := exp_le_secant ht0 htT hT_small
    have hexpT_ub : Real.exp t ≤ 1 + T + T ^ 2 :=
      (Real.exp_le_exp.mpr htT).trans (exp_le_quad hT0 hT_small)
    have hprod_cur : (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) ≤
        (X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t) := by
      rw [hexp_cur] at hcur_le
      have hxub : (x_cur : ℝ) ≤ (X0_hi : ℝ) * Real.exp t :=
        hcur_le.trans (mul_le_mul_of_nonneg_right hX_hi (Real.exp_pos _).le)
      have hxnn : (0 : ℝ) ≤ (x_cur : ℝ) := by positivity
      have h1 : (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) ≤
          (x_cur : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) :=
        mul_le_mul_of_nonneg_left hlog1 hxnn
      have h2 : (x_cur : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) ≤
          (X0_hi : ℝ) * Real.exp t * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) :=
        mul_le_mul_of_nonneg_right hxub (by positivity)
      have h3 : Real.exp t * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) ≤
          (1 + (1 + T / 2 + T ^ 2 / 4) * t) * ((L0_num : ℝ) / (2 * (M : ℝ))) + (1 + T + T ^ 2) * t := by
        have ha := mul_le_mul_of_nonneg_right hexpt_sec (show (0 : ℝ) ≤ (L0_num : ℝ) / (2 * (M : ℝ)) by positivity)
        have hb := mul_le_mul_of_nonneg_right hexpT_ub ht0
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (X0_hi : ℝ) by positivity)
      linarith
    have hH_mul : (840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r ≤
        (840 * M : ℝ) * alpha47 * ((X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t)) *
          ((H_hi : ℝ) / (Q56 : ℝ)) := by
      have ha_pos : (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 := by unfold alpha47; positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_cur ha_pos) hH_nn
      have h2 := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 *
        ((X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t)) by positivity)
      linarith
    have hc3c := le_cdiv_real (a := 840 * 1605264998400 * H_hi * X0_hi * L0_num)
      (b := 11573306655157 * Q56 * 2) (by decide)
    have hc3s := le_cdiv_real
      (a := 840 * 1605264998400 * H_hi * X0_hi *
        (L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2)))
      (b := 11573306655157 * Q56 * M ^ 3) (by decide)
    have hrat_eq :
        (840 * M : ℝ) * alpha47 * ((X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t)) *
          ((H_hi : ℝ) / (Q56 : ℝ)) =
        ((840 * 1605264998400 * H_hi * X0_hi * L0_num : ℕ) : ℝ) / ((11573306655157 * Q56 * 2 : ℕ) : ℝ) +
        ((840 * 1605264998400 * H_hi * X0_hi *
          (L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * M ^ 3 : ℕ) : ℝ) * (u : ℝ) := by
      unfold alpha47; dsimp [T, t]; push_cast
      field_simp [hMpos.ne', hQ56pos.ne']; ring
    have hc3s_u := mul_le_mul_of_nonneg_right hc3s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    have hrhs : (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) =
        -((840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) := by ring
    linarith [hH_mul, hrat_eq, hc3c, hc3s_u, hrhs]
  -- Term 4
  have hterm4 :
      (((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) / (11573306655157 : ℤ) : ℤ) : ℝ) +
      (((((840 * M * wcB : ℕ) : ℤ) * L_lo) / (Q56 : ℤ) : ℤ) : ℝ) ≤
      (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r + (wcB : ℝ) * L_r) := by
    have h4a := int_ediv_le_real (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) (b := 11573306655157) (by decide)
    have h4b := int_ediv_le_real (((840 * M * wcB : ℕ) : ℤ) * L_lo) (b := Q56) (by decide)
    have heq4a : ((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int : ℤ) : ℝ) / (11573306655157 : ℝ) =
        (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r) := by
      rw [hM]; unfold alpha47; push_cast; ring
    have heq4b : ((((840 * M * wcB : ℕ) : ℤ) * L_lo : ℤ) : ℝ) / (Q56 : ℝ) ≤
        (840 * M : ℝ) * ((wcB : ℝ) * L_r) := by
      have h1 : ((((840 * M * wcB : ℕ) : ℤ) * L_lo : ℤ) : ℝ) / (Q56 : ℝ) =
          (840 * M : ℝ) * (wcB : ℝ) * ((L_lo : ℝ) / (Q56 : ℝ)) := by push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (840 * M : ℝ) * (wcB : ℝ) by positivity)
      linarith
    linarith [h4a, h4b, heq4a, heq4b]
  -- Term 5
  have hterm5 :
      (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) -
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 + 420 * 15 * L_end_num : ℕ) : ℝ) ≤
      (840 * M : ℝ) * (-err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r) -
        15 * Real.log (x_cur : ℝ)) := by
    have h5neg : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
        (840 * M : ℝ) * err47 * (Real.log (B : ℝ) * A_r + AL_r) := by
      have hd : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
          ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h1 : ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) =
          (840 * M : ℝ) * err47 * (((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ)) := by
        unfold err47; push_cast; field_simp [hQ56pos.ne']
      have h2 : ((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ) ≤
          Real.log (B : ℝ) * A_r + AL_r := by
        rw [hA]
        have := mul_le_mul_of_nonneg_right hlogB (show (0 : ℝ) ≤ (A_int : ℝ) by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    have h5pos : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r) + 15 * Real.log (x_cur : ℝ)) ≤
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 + 420 * 15 * L_end_num : ℕ) : ℝ) := by
      have hc := le_cdiv_real (a := 840 * 34816 * L_end_num * A_int) (b := 25) (by decide)
      have h1 : (840 * M : ℝ) * err47 * (2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ)) =
          ((840 * 34816 * L_end_num * A_int : ℕ) : ℝ) / (25 : ℝ) := by
        unfold err47; push_cast; field_simp [hMpos.ne']; ring
      have h2 : (840 * M : ℝ) * (15 * ((L_end_num : ℝ) / (2 * (M : ℝ)))) =
          ((420 * 15 * L_end_num : ℕ) : ℝ) := by
        push_cast; field_simp [hMpos.ne']; ring
      have h3 : 2 * Real.log (x_cur : ℝ) * A_r ≤ 2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ) := by
        rw [hA]; exact mul_le_mul_of_nonneg_right (by linarith [hlog_end]) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_end (by norm_num : (0 : ℝ) ≤ 15))
        (show (0 : ℝ) ≤ (840 * M : ℝ) by positivity)
      simp only [Nat.cast_ofNat] at hc
      rw [Nat.cast_add]
      have hlhs : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r) + 15 * Real.log (x_cur : ℝ)) =
          (840 * M : ℝ) * err47 * (2 * Real.log (x_cur : ℝ) * A_r) +
            (840 * M : ℝ) * (15 * Real.log (x_cur : ℝ)) := by ring
      linarith [hc, h1, h2, h4, h5, hlhs]
    linarith [h5neg, h5pos]
  dsimp only [tileAffineBoundsUp]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  dsimp only [km, L_end_num] at hterm1 hterm3 hterm4 hterm5
  linarith [hterm1, hterm3, hterm4, hterm5]

-- ---- Lower-bound tile affine majorant for x_next * (1 - 1 / (10080 * log x_next)) ----
def tileAffineBoundsLo (j0 K X0_lo X0_hi H_lo : ℕ) (M_int L_hi : ℤ)
    (A_int AL_lo wcB logBLo56 : ℕ) : ℤ × ℤ :=
  let km := K - 1
  let L_next_num := 2 * j0 + 5 + 4 * km
  let rateLo := 5040 * L_next_num - M
  -- 1. +(1 - 1 / (10080 * log x_next)) * x_next <= ((5040*L_next - M) / (5040*L_next)) * x_next
  let poly1 := M ^ 2 + 2 * M + 4
  let c1_const : ℤ := ((cdiv (rateLo * X0_hi * poly1) (6 * L_next_num * M) : ℕ) : ℤ)
  let c1_slope : ℤ := ((cdiv (rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2) (6 * L_next_num * M ^ 4) : ℕ) : ℤ)
  -- 3. -alpha47 * x_cur * (log x_cur - 1) * H_r
  let L0_lo_num := 4 * j0 + 1 - 4 * M
  let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
  let c3_const : ℤ :=
    -(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) / (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℤ) +
    ((840 * M * 40 : ℕ) : ℤ)
  let c3_slope : ℤ :=
    -(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) / (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℤ)
  -- 4. -alpha47 * B * M_r + wcB * L_r
  let c4_const : ℤ :=
    (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int + 11573306655156) / (11573306655157 : ℤ) +
    (((840 * M * wcB : ℕ) : ℤ) * L_hi + ((Q56 - 1 : ℕ) : ℤ)) / (Q56 : ℤ)
  -- 5. +err47 * ((2 * log x_cur - log B) * A_r - AL_r)
  let L_end_num := 2 * j0 + 1 + 4 * km
  let c5_pos : ℤ := ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℤ)
  let c5_neg : ℤ := (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℤ)
  let c5_const : ℤ := c5_pos - c5_neg
  (c1_const + c3_const + c4_const + c5_const, c1_slope + c3_slope)

set_option maxHeartbeats 800000 in
theorem tileAffineBoundsLo_spec
    {j0 K X0_lo X0_hi H_lo : ℕ} {M_int L_hi : ℤ} {A_int AL_lo wcB logBLo56 : ℕ}
    {H_r M_r L_r A_r AL_r : ℝ}
    (hj0_lo : 4 * M ≤ 4 * j0 + 1) (hj0_hi : j0 ≤ jMax)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hH_lo : (H_lo : ℝ) / (Q56 : ℝ) ≤ H_r)
    (hH_ub : (H_lo : ℝ) / (Q56 : ℝ) ≤ 2)
    (hM : M_r = (M_int : ℝ))
    (hL : L_r ≤ (L_hi : ℝ) / (Q56 : ℝ))
    (hA : A_r = (A_int : ℝ))
    (hAL : (AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_r)
    (hlogB : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ))
    (u : ℕ) (hu : u < K)
    {x_cur x_next : ℕ}
    (hcur_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x_cur : ℝ))
    (hcur_le : (x_cur : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)))
    (hcur_pos : 0 < x_cur)
    (hlog_cur_ge : (((j0 + 2 * u : ℕ) : ℝ) + 1 / 4) / (M : ℝ) ≤ Real.log (x_cur : ℝ))
    (hnext_gt1 : 1 < x_next)
    (hnext_le : (x_next : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ))) :
    let ab := tileAffineBoundsLo j0 K X0_lo X0_hi H_lo M_int L_hi A_int AL_lo wcB logBLo56
    (840 * M : ℝ) * (
      ((x_next : ℝ) - (x_next : ℝ) / ((10080 : ℝ) * Real.log (x_next : ℝ)))
      - alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r
      - alpha47 * (B : ℝ) * M_r
      + (wcB : ℝ) * L_r
      + err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)) ≤
    (ab.1 : ℝ) + (ab.2 : ℝ) * (u : ℝ) := by
  let km := K - 1
  let E0 := Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ))
  let t : ℝ := (2 * (u : ℝ)) / (M : ℝ)
  let T : ℝ := (2 * (km : ℝ)) / (M : ℝ)
  let L_next_num : ℕ := 2 * j0 + 5 + 4 * km
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hQ56pos : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hkm_lt : km < 1024 := by dsimp [km]; omega
  have hu_le : u ≤ km := by dsimp [km]; omega
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    dsimp [t, T]
    apply div_le_div_of_nonneg_right _ hMpos.le
    have : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
    linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT_small : T ≤ 1 / 100 := by
    dsimp [T]
    have hkmR : (km : ℝ) ≤ 1024 := by exact_mod_cast (show km ≤ 1024 by omega)
    have hMval : (M : ℝ) = 11599872 := by norm_num [M]
    rw [hMval]; linarith
  have hLnext_pos : (0 : ℝ) < (L_next_num : ℝ) := by dsimp [L_next_num]; positivity
  have hM_le_5040L : M ≤ 5040 * L_next_num := by dsimp [L_next_num]; omega
  have hexp_cur : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) = E0 * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_next : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) =
      E0 * Real.exp ((2 : ℝ) / (M : ℝ)) * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hlog_next_pos : 0 < Real.log (x_next : ℝ) := Real.log_pos (by exact_mod_cast hnext_gt1)
  have hlog_next_le : Real.log (x_next : ℝ) ≤ (L_next_num : ℝ) / (2 * (M : ℝ)) := by
    have hxpos : (0 : ℝ) < x_next := by exact_mod_cast (lt_trans Nat.zero_lt_one hnext_gt1)
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hnext_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ) ≤
        (L_next_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [L_next_num]
      have hu' : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
      rw [le_div_iff₀ (by positivity)]
      have hL : (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) * (2 * (M : ℝ)) =
          2 * (j0 : ℝ) + 4 * (u : ℝ) + 5 := by push_cast; field_simp [hMpos.ne']; ring
      rw [hL]; push_cast; linarith only [hu']
    linarith
  have hrate_lo : 1 - 1 / ((10080 : ℝ) * Real.log (x_next : ℝ)) ≤
      1 - (M : ℝ) / (5040 * (L_next_num : ℝ)) := by
    have hinv : (M : ℝ) / (5040 * (L_next_num : ℝ)) ≤ 1 / ((10080 : ℝ) * Real.log (x_next : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_next_le (by norm_num : (0 : ℝ) ≤ 10080 * (M : ℝ))
      have h2 : 10080 * (M : ℝ) * ((L_next_num : ℝ) / (2 * (M : ℝ))) = 5040 * (L_next_num : ℝ) := by
        field_simp [hMpos.ne']; ring
      linarith
    linarith
  -- Term 1
  have hterm1 :
      let rateLo := 5040 * L_next_num - M
      let poly1 := M ^ 2 + 2 * M + 4
      (840 * M : ℝ) * ((x_next : ℝ) - (x_next : ℝ) / ((10080 : ℝ) * Real.log (x_next : ℝ))) ≤
      ((cdiv (rateLo * X0_hi * poly1) (6 * L_next_num * M) : ℕ) : ℝ) +
      ((cdiv (rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2) (6 * L_next_num * M ^ 4) : ℕ) : ℝ) * (u : ℝ) := by
    dsimp only
    let rateLo := 5040 * L_next_num - M
    let poly1 := M ^ 2 + 2 * M + 4
    have hexp2 : Real.exp ((2 : ℝ) / (M : ℝ)) ≤ 1 + 2 / (M : ℝ) + 4 / (M : ℝ) ^ 2 := by
      have h := exp_le_quad (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ)) (by norm_num [M])
      have hsq : ((2 : ℝ) / (M : ℝ)) ^ 2 = 4 / (M : ℝ) ^ 2 := by ring
      linarith
    have hexp2_eq : 1 + 2 / (M : ℝ) + 4 / (M : ℝ) ^ 2 = (poly1 : ℝ) / (M : ℝ) ^ 2 := by
      dsimp [poly1]; push_cast; field_simp [hMpos.ne']
    have hexpt_sec : Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := exp_le_secant ht0 htT hT_small
    rw [hexp_next] at hnext_le
    have hxn_ub : (x_next : ℝ) ≤ (X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) * (1 + (1 + T / 2 + T ^ 2 / 4) * t) := by
      have h1 : E0 * Real.exp ((2 : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) := by
        rw [← hexp2_eq]
        exact mul_le_mul hX_hi hexp2 (Real.exp_pos _).le (by positivity)
      have h2 := mul_le_mul h1 hexpt_sec (Real.exp_pos _).le (by positivity)
      exact hnext_le.trans h2
    have hrate_nn : (0 : ℝ) ≤ 1 - (M : ℝ) / (5040 * (L_next_num : ℝ)) := by
      have h1 : (M : ℝ) ≤ 5040 * (L_next_num : ℝ) := by exact_mod_cast hM_le_5040L
      have h2 : (M : ℝ) / (5040 * (L_next_num : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
      linarith
    have hstep1 : (840 * M : ℝ) * ((x_next : ℝ) - (x_next : ℝ) / ((10080 : ℝ) * Real.log (x_next : ℝ))) ≤
        (840 * M : ℝ) * (1 - (M : ℝ) / (5040 * (L_next_num : ℝ))) * (x_next : ℝ) := by
      have hx_eq : (x_next : ℝ) - (x_next : ℝ) / ((10080 : ℝ) * Real.log (x_next : ℝ)) =
          (1 - 1 / ((10080 : ℝ) * Real.log (x_next : ℝ))) * (x_next : ℝ) := by ring
      rw [hx_eq]
      have hm := mul_le_mul_of_nonneg_right hrate_lo (by positivity : (0 : ℝ) ≤ (x_next : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (840 * M : ℝ))
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hxn_ub
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 - (M : ℝ) / (5040 * (L_next_num : ℝ))) by positivity)
    have hrat_eq :
        (840 * M : ℝ) * (1 - (M : ℝ) / (5040 * (L_next_num : ℝ))) *
          ((X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) * (1 + (1 + T / 2 + T ^ 2 / 4) * t)) =
        ((rateLo * X0_hi * poly1 : ℕ) : ℝ) / ((6 * L_next_num * M : ℕ) : ℝ) +
        ((rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2 : ℕ) : ℝ) / ((6 * L_next_num * M ^ 4 : ℕ) : ℝ) * (u : ℝ) := by
      dsimp [rateLo, poly1, T, t]
      push_cast [Nat.cast_sub hM_le_5040L]
      field_simp [hMpos.ne', hLnext_pos.ne']; ring
    have hc1c := le_cdiv_real (a := rateLo * X0_hi * poly1) (b := 6 * L_next_num * M)
      (by dsimp [L_next_num, M]; positivity)
    have hc1s := le_cdiv_real (a := rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2)
      (b := 6 * L_next_num * M ^ 4) (by dsimp [L_next_num, M]; positivity)
    have hc1s_u := mul_le_mul_of_nonneg_right hc1s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    linarith [hstep1, hstep2, hrat_eq, hc1c, hc1s_u]
  -- Term 3
  have hterm3 :
      let L0_lo_num := 4 * j0 + 1 - 4 * M
      let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
      (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) ≤
      (-(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) / (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℝ) +
        ((840 * M * 40 : ℕ) : ℝ)) +
      (-(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) / (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℝ)) * (u : ℝ) := by
    dsimp only
    let L0_lo_num := 4 * j0 + 1 - 4 * M
    let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
    have hMkm : km ≤ M := by dsimp [M]; omega
    have hL0_eq : ((4 * j0 + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) - 1 = (L0_lo_num : ℝ) / (4 * (M : ℝ)) := by
      dsimp [L0_lo_num]; rw [Nat.cast_sub hj0_lo]; push_cast; field_simp [hMpos.ne']
    have hlog1_ge : (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t ≤ Real.log (x_cur : ℝ) - 1 := by
      have h1 : (((j0 + 2 * u : ℕ) : ℝ) + 1 / 4) / (M : ℝ) = ((4 * j0 + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) + t := by
        dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
      linarith [hlog_cur_ge, h1, hL0_eq]
    have hlog1_nn : 0 ≤ (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t := by positivity
    have hlog_cur_ub : (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t ≤ 40 := by
      have h1 : (L0_lo_num : ℝ) ≤ 4 * (jMax : ℝ) + 1 := by
        dsimp [L0_lo_num]; rw [Nat.cast_sub hj0_lo]; push_cast
        have : (j0 : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hj0_hi
        linarith
      have h2 : (4 * (jMax : ℝ) + 1) / (4 * (M : ℝ)) ≤ 33 := by norm_num [jMax, M]
      have h3 : (L0_lo_num : ℝ) / (4 * (M : ℝ)) ≤ (4 * (jMax : ℝ) + 1) / (4 * (M : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith [htT, hT_small]
    have hexp_mid : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := exp_ge_midpoint hT0
    have hmid_nn : 0 ≤ (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
      have : 0 ≤ 1 - T / 2 + t := by linarith
      positivity
    rw [hexp_cur] at hcur_ge
    have hx_ge : (X0_lo : ℝ) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) - 1 ≤ (x_cur : ℝ) := by
      have h1 := mul_le_mul hX_lo hexp_mid hmid_nn (Real.exp_pos _).le
      linarith
    have hH_nn : 0 ≤ (H_lo : ℝ) / (Q56 : ℝ) := by positivity
    have hHr_nn : 0 ≤ H_r := hH_nn.trans hH_lo
    have hprod_ge : ((X0_lo : ℝ) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) - 1) *
        ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) ≤ (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hx_ge hlog1_nn
      have h2 := mul_le_mul_of_nonneg_left hlog1_ge (show (0 : ℝ) ≤ (x_cur : ℝ) by positivity)
      linarith
    have hdrop_t2 : ((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
        (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t ≤
        (1 - T / 2 + t) * ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) := by
      have hEq : (1 - T / 2 + t) * ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) -
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t) = t ^ 2 := by ring
      linarith only [hEq, sq_nonneg t]
    have hlin_ge : (X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
        (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t) - 40 ≤
        (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hdrop_t2
        (show (0 : ℝ) ≤ (X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) by positivity)
      linarith [hprod_ge, hlog_cur_ub]
    have hA_mul : (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) *
        ((X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t)) -
        ((840 * M * 40 : ℕ) : ℝ) ≤
        (840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r := by
      have ha_nn : (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 := by unfold alpha47; positivity
      have ha_le1 : alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) ≤ 1 := by
        have ha1 : alpha47 ≤ 1 / 2 := by unfold alpha47; norm_num
        nlinarith only [ha1, hH_ub, hH_nn]
      have h40 : (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) * 40 ≤ ((840 * M * 40 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hMpos, ha_le1]
      have hstep1 := mul_le_mul_of_nonneg_left hlin_ge
        (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) by positivity)
      have hstep2 := mul_le_mul_of_nonneg_left hH_lo
        (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 * ((x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1)) by
          have : 0 ≤ Real.log (x_cur : ℝ) - 1 := hlog1_nn.trans hlog1_ge
          positivity)
      linarith
    have hrat_eq :
        (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) *
          ((X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
              (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t)) =
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 8 * M ^ 3 : ℕ) : ℝ) +
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 4 * M ^ 3 : ℕ) : ℝ) * (u : ℝ) := by
      unfold alpha47; dsimp [midPoly, T, t]
      push_cast [Nat.cast_sub hMkm]
      field_simp [hMpos.ne', hQ56pos.ne']; ring
    have hd3c : (((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) /
        (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℝ) ≤
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 8 * M ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
    have hd3s : (((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) /
        (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℝ) ≤
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 4 * M ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
    have hd3s_u := mul_le_mul_of_nonneg_right hd3s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    linarith [hA_mul, hrat_eq, hd3c, hd3s_u]
  -- Term 4
  have hterm4 :
      (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r + (wcB : ℝ) * L_r) ≤
      ((((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int + 11573306655156) / (11573306655157 : ℤ) : ℤ) : ℝ)) +
      (((((840 * M * wcB : ℕ) : ℤ) * L_hi + ((Q56 - 1 : ℕ) : ℤ)) / (Q56 : ℤ) : ℤ) : ℝ) := by
    have h4a := real_le_int_cdiv (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) (b := 11573306655157) (by decide)
    have h4b := real_le_int_cdiv (((840 * M * wcB : ℕ) : ℤ) * L_hi) (b := Q56) (by decide)
    have heq4a : ((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int : ℤ) : ℝ) / (11573306655157 : ℝ) =
        (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r) := by
      rw [hM]; unfold alpha47; push_cast; ring
    have heq4b : (840 * M : ℝ) * ((wcB : ℝ) * L_r) ≤
        ((((840 * M * wcB : ℕ) : ℤ) * L_hi : ℤ) : ℝ) / (Q56 : ℝ) := by
      have h1 : ((((840 * M * wcB : ℕ) : ℤ) * L_hi : ℤ) : ℝ) / (Q56 : ℝ) =
          (840 * M : ℝ) * (wcB : ℝ) * ((L_hi : ℝ) / (Q56 : ℝ)) := by push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (840 * M : ℝ) * (wcB : ℝ) by positivity)
      linarith
    linarith [h4a, h4b, heq4a, heq4b]
  -- Term 5
  have hlog_cur : Real.log (x_cur : ℝ) ≤ ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
    have hxpos : (0 : ℝ) < x_cur := by exact_mod_cast hcur_pos
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hcur_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    linarith
  have hterm5 :
      let L_end_num := 2 * j0 + 1 + 4 * km
      (840 * M : ℝ) * (err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)) ≤
      ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℝ) -
        (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) := by
    dsimp only
    let L_end_num := 2 * j0 + 1 + 4 * km
    have hlog_end : Real.log (x_cur : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      have : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
        dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
      linarith [hlog_cur, htT]
    have h5neg : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
        (840 * M : ℝ) * err47 * (Real.log (B : ℝ) * A_r + AL_r) := by
      have hd : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
          ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h1 : ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) =
          (840 * M : ℝ) * err47 * (((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ)) := by
        unfold err47; push_cast; field_simp [hQ56pos.ne']
      have h2 : ((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ) ≤
          Real.log (B : ℝ) * A_r + AL_r := by
        rw [hA]
        have := mul_le_mul_of_nonneg_right hlogB (show (0 : ℝ) ≤ (A_int : ℝ) by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    have h5pos : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r)) ≤
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℝ) := by
      have hc := le_cdiv_real (a := 840 * 34816 * L_end_num * A_int) (b := 25) (by decide)
      have h1 : (840 * M : ℝ) * err47 * (2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ)) =
          ((840 * 34816 * L_end_num * A_int : ℕ) : ℝ) / (25 : ℝ) := by
        unfold err47; push_cast; field_simp [hMpos.ne']; ring
      have h3 : 2 * Real.log (x_cur : ℝ) * A_r ≤ 2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ) := by
        rw [hA]; exact mul_le_mul_of_nonneg_right (by linarith [hlog_end]) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    linarith [h5neg, h5pos]
  dsimp only [tileAffineBoundsLo]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  dsimp only [km, L_next_num] at hterm1 hterm3 hterm4 hterm5
  linarith [hterm1, hterm3, hterm4, hterm5]

end M847f.TileBound

end

-- ==================== m847f_basesieve.lean ====================

noncomputable section

namespace M847f.BaseSieve
open M847f.Const

open Finset



theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b ^ n) b]
    omega

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp [word, Finset.mul_sum, mul_assoc]

theorem word_mul_right (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp only [word, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (hle : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  apply word_congr
  intro i hi
  have := hle i hi
  omega

def lane (w i x : ℕ) : ℕ := (x >>> (w * i)) % (2 ^ w)

private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b)
    (val : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) :
    (word b n f / b ^ i) % b = f i := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound b i f (fun j hj => val j (by omega))
  have v := val i hi
  have bp : 0 < b ^ i := Nat.pow_pos hb
  rw [eq, word_split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, word_split]
  simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one,
    pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi

theorem word_testBit {w n i j : ℕ} (f : ℕ → ℕ) (hf : ∀ r < n, f r < 2 ^ w)
    (hi : i < n) (hj : j < w) :
    (word (2 ^ w) n f).testBit (w * i + j) = (f i).testBit j := by
  have h := congrArg (fun z : ℕ => z.testBit j) (lane_word w n f hf hi)
  simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true,
    Bool.true_and] using h

theorem high_bit {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : w * n ≤ t) :
    (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

theorem word_eq_of_testBit {w n x : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hlo : ∀ i < n, ∀ j < w, x.testBit (w * i + j) = (f i).testBit j)
    (hhi : ∀ t, w * n ≤ t → x.testBit t = false) :
    x = word (2 ^ w) n f := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w * n
  · let i := t / w
    let j := t % w
    have hi : i < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
    have hj : j < w := Nat.mod_lt _ hw
    have eq : w * i + j = t := Nat.div_add_mod t w
    rw [← eq, hlo i hi j hj, word_testBit f hf hi hj]
  · rw [hhi t (by omega), high_bit f hf (by omega)]

theorem word_and {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i) := by
  have hfg : ∀ i < n, (f i &&& g i) < 2 ^ w := fun i hi =>
    lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply word_eq_of_testBit hw _ hfg
  · intro i hi j hj
    rw [Nat.testBit_and, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_and]
  · intro t ht
    rw [Nat.testBit_and, high_bit f hf ht, Bool.false_and]

theorem word_or {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ||| word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ||| g i) := by
  have hfg : ∀ i < n, (f i ||| g i) < 2 ^ w := fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)
  apply word_eq_of_testBit hw _ hfg
  · intro i hi j hj
    rw [Nat.testBit_or, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_or]
  · intro t ht
    rw [Nat.testBit_or, high_bit f hf ht, high_bit g hg ht, Bool.false_or]

theorem word_xor {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ^^^ word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ^^^ g i) := by
  have hfg : ∀ i < n, (f i ^^^ g i) < 2 ^ w := fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)
  apply word_eq_of_testBit hw _ hfg
  · intro i hi j hj
    rw [Nat.testBit_xor, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_xor]
  · intro t ht
    rw [Nat.testBit_xor, high_bit f hf ht, high_bit g hg ht, Bool.xor_self]

theorem word_shr_and {w n s k : ℕ} (hw : 0 < w) (hsk : s + k ≤ w) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) :
    ((word (2 ^ w) n f) >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ k - 1) =
      word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ k) := by
  have hm : ∀ i < n, 2 ^ k - 1 < 2 ^ w := fun _ _ => by
    have : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hout : ∀ i < n, (f i >>> s) % 2 ^ k < 2 ^ w := fun _ _ =>
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  apply word_eq_of_testBit hw _ hout
  · intro i hi j hj
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hm hi hj,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hjk : j < k
    · have hjs : j + s < w := by omega
      have heq : s + (w * i + j) = w * i + (s + j) := by omega
      rw [heq, word_testBit f hf hi (by omega)]
      simp [hjk]
    · simp [hjk]
  · intro t ht
    rw [Nat.testBit_and, high_bit _ hm ht, Bool.and_false]

/-- Binary divide-and-conquer builder for `word (2^w) (2^d) (fun i => f (base + i))`. -/
def buildWord (w : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, base, f => f base
  | d + 1, base, f =>
      let half := (1 : ℕ) <<< d
      let lo := buildWord w d base f
      let hi := buildWord w d (base + half) f
      lo + (hi <<< (w * half))

theorem buildWord_eq (w d base : ℕ) (f : ℕ → ℕ) :
    buildWord w d base f = word (2 ^ w) (2 ^ d) (fun i => f (base + i)) := by
  induction d generalizing base with
  | zero => simp [buildWord, word]
  | succ d ih =>
    simp only [buildWord, Nat.one_shiftLeft]
    rw [ih base, ih (base + 2 ^ d), Nat.shiftLeft_eq, pow_mul, mul_comm _ ((2 ^ w) ^ 2 ^ d)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow, word_split]
    congr 2
    apply word_congr
    intro j _
    rw [Nat.add_assoc]

/-- Exact lane-wise `rem96` for `v_i < 18000000000`, `p <= 47`, `2^36 <= p * m < 2^36 + p`. -/
def rem96 (mask35 : ℕ) (v p m : ℕ) : ℕ :=
  v - p * (((v * m) >>> 40) &&& mask35)

private theorem testBit_add_two_pow_mul_of_lt {a b k j : ℕ} (_ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k * b).testBit j = a.testBit j := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  have hdiv : (a + 2 ^ k * b) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) * b := by
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (k - j) * b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
  obtain ⟨m, hm⟩ := heven
  rw [hm, Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
    Nat.add_mul_mod_self_left]

private theorem testBit_add_two_pow_mul_of_ge {a b k j : ℕ} (ha : a < 2 ^ k) (hj : k ≤ j) :
    (a + 2 ^ k * b).testBit j = b.testBit (j - k) := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem div_magic40 {x p m : ℕ} (hp : 0 < p) (hxp : x * p < 2 ^ 40)
    (hlo : 2 ^ 40 ≤ p * m) (hhi : p * m < 2 ^ 40 + p) :
    (x * m) >>> 40 = x / p := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : (x / p) * 2 ^ 40 ≤ x * m := by
    have hmul : (x / p) * (p * m) ≤ x * m := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m (Nat.div_mul_le_self x p)
    have h2 : (x / p) * 2 ^ 40 ≤ (x / p) * (p * m) := Nat.mul_le_mul_left _ hlo
    omega
  have h2 : x * m < (x / p + 1) * 2 ^ 40 := by
    have hdiv := Nat.div_add_mod x p
    have hrem := Nat.mod_lt x hp
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hpm' : x * (p * m) < x * (2 ^ 40 + p) := Nat.mul_lt_mul_of_pos_left hhi (by omega)
      have hbound : p * (x * m) < p * ((x / p + 1) * 2 ^ 40) := by
        have hxlt : x * 2 ^ 40 + x * p < p * ((x / p + 1) * 2 ^ 40) := by
          have : x ≤ p * (x / p) + (p - 1) := by omega
          nlinarith
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left hbound
  exact Nat.div_eq_of_lt_le h1 h2

theorem rem96_spec {n p m : ℕ} (hp : 0 < p) (hp47 : p ≤ 47)
    (hlo : 2 ^ 40 ≤ p * m) (hhi : p * m < 2 ^ 40 + p)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i < 18000000000) :
    let mask35 := word (2 ^ 96) n (fun _ => 2 ^ 35 - 1)
    rem96 mask35 (word (2 ^ 96) n f) p m = word (2 ^ 96) n (fun i => f i % p) := by
  intro mask35
  have hm_le : m ≤ 2 ^ 40 := by
    by_cases hp1 : p = 1
    · subst hp1; omega
    · have : 2 * m ≤ p * m := Nat.mul_le_mul_right m (by omega)
      omega
  have hfm : ∀ i < n, f i * m < 2 ^ 96 := fun i hi => by
    have := hf i hi
    have : 18000000000 * 2 ^ 40 < 2 ^ 96 := by decide
    nlinarith
  have hq_eq : ∀ i < n, ((f i * m) >>> 40) % 2 ^ 35 = f i / p := fun i hi => by
    have hfi := hf i hi
    have hxp : f i * p < 2 ^ 40 := by
      have : 18000000000 * 37 < 2 ^ 40 := by decide
      nlinarith
    rw [div_magic40 hp hxp hlo hhi, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  unfold rem96
  rw [word_mul_right, word_shr_and (w := 96) (by decide) (by decide) _ hfm,
    word_congr hq_eq, word_mul_left, word_sub]
  · apply word_congr
    intro i _
    have := Nat.div_add_mod (f i) p
    omega
  · intro i _
    exact Nat.mul_div_le (f i) p

/-- Lane-wise `cop96`: returns 1 if `f i % p != 0`, else 0. -/
def cop96 (ones mask35 add63 : ℕ) (v p m : ℕ) : ℕ :=
  ((rem96 mask35 v p m + add63) >>> 6) &&& ones

theorem cop96_spec {n p m : ℕ} (hp : 0 < p) (hp47 : p ≤ 47)
    (hlo : 2 ^ 40 ≤ p * m) (hhi : p * m < 2 ^ 40 + p)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i < 18000000000) :
    let ones := word (2 ^ 96) n (fun _ => 1)
    let mask35 := word (2 ^ 96) n (fun _ => 2 ^ 35 - 1)
    let add63 := word (2 ^ 96) n (fun _ => 63)
    cop96 ones mask35 add63 (word (2 ^ 96) n f) p m =
      word (2 ^ 96) n (fun i => if f i % p ≠ 0 then 1 else 0) := by
  intro ones mask35 add63
  unfold cop96
  rw [rem96_spec hp hp47 hlo hhi f hf, word_add]
  have hbd : ∀ i < n, f i % p + 63 < 2 ^ 96 := fun i _ => by
    have := Nat.mod_lt (f i) hp
    omega
  have h1 : ones = word (2 ^ 96) n (fun _ => 2 ^ 1 - 1) := rfl
  rw [h1, word_shr_and (w := 96) (by decide) (by decide) _ hbd]
  apply word_congr
  intro i _
  have hmod := Nat.mod_lt (f i) hp
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hz : f i % p = 0
  · simp [hz]
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
    have hdiv : (f i % p + 63) / 64 = 1 := by omega
    rw [show (2 : ℕ) ^ 6 = 64 by decide, hdiv]; decide

/-- Lane-wise `min96` for `a_i, b_i < 2^95`. -/
def min96 (guard96 : ℕ) (ones96 : ℕ) (a b : ℕ) : ℕ :=
  let bit := ((guard96 + b - a) >>> 95) &&& ones96
  let sel := (bit <<< 96) - bit
  b ^^^ ((a ^^^ b) &&& sel)

theorem min96_spec {n : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ 95) (hg : ∀ i < n, g i < 2 ^ 95) :
    let guard96 := word (2 ^ 96) n (fun _ => 2 ^ 95)
    let ones96 := word (2 ^ 96) n (fun _ => 1)
    min96 guard96 ones96 (word (2 ^ 96) n f) (word (2 ^ 96) n g) =
      word (2 ^ 96) n (fun i => min (f i) (g i)) := by
  intro guard96 ones96
  unfold min96
  have hdiff : guard96 + word (2 ^ 96) n g - word (2 ^ 96) n f =
      word (2 ^ 96) n (fun i => 2 ^ 95 + g i - f i) := by
    rw [word_add, word_sub]
    intro i hi
    have := hf i hi
    omega
  have hdiff_lt : ∀ i < n, 2 ^ 95 + g i - f i < 2 ^ 96 := fun i hi => by
    have := hg i hi
    have : 2 ^ 95 + 2 ^ 95 = 2 ^ 96 := by decide
    omega
  have hbit : ((guard96 + word (2 ^ 96) n g - word (2 ^ 96) n f) >>> 95) &&& ones96 =
      word (2 ^ 96) n (fun i => if f i ≤ g i then 1 else 0) := by
    rw [hdiff]
    have h1 : ones96 = word (2 ^ 96) n (fun _ => 2 ^ 1 - 1) := rfl
    rw [h1, word_shr_and (w := 96) (by decide) (by decide) _ hdiff_lt]
    apply word_congr
    intro i hi
    have hfi := hf i hi
    have hgi := hg i hi
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hle : f i ≤ g i
    · simp only [hle, ↓reduceIte]
      have hdiv : (2 ^ 95 + g i - f i) / 2 ^ 95 = 1 := by omega
      rw [hdiv]; decide
    · simp only [hle, ↓reduceIte]
      have hdiv : (2 ^ 95 + g i - f i) / 2 ^ 95 = 0 := by omega
      rw [hdiv]; decide
  have hsel : ((word (2 ^ 96) n (fun i => if f i ≤ g i then 1 else 0)) <<< 96) -
      word (2 ^ 96) n (fun i => if f i ≤ g i then 1 else 0) =
      word (2 ^ 96) n (fun i => if f i ≤ g i then 2 ^ 96 - 1 else 0) := by
    rw [Nat.shiftLeft_eq, word_mul_right, word_sub]
    · apply word_congr
      intro i _
      split_ifs <;> simp
    · intro i _
      split_ifs <;> omega
  dsimp only
  rw [hbit, hsel]
  have hf96 : ∀ i < n, f i < 2 ^ 96 := fun i hi => lt_trans (hf i hi) (by decide)
  have hg96 : ∀ i < n, g i < 2 ^ 96 := fun i hi => lt_trans (hg i hi) (by decide)
  have hs96 : ∀ i < n, (if f i ≤ g i then 2 ^ 96 - 1 else 0) < 2 ^ 96 := fun i _ => by
    split_ifs <;> decide
  rw [word_xor (by decide) f g hf96 hg96,
    word_and (by decide) _ _ (fun i hi => Nat.xor_lt_two_pow (hf96 i hi) (hg96 i hi)) hs96,
    word_xor (by decide) g _ hg96 (fun i hi => lt_of_le_of_lt Nat.and_le_right (hs96 i hi))]
  apply word_congr
  intro i hi
  by_cases hle : f i ≤ g i
  · simp only [hle, ↓reduceIte, min_eq_left hle]
    have hmask : (f i ^^^ g i) &&& (2 ^ 96 - 1) = f i ^^^ g i := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (hf96 i hi) (hg96 i hi))]
    rw [hmask, Nat.xor_comm (f i) (g i), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · simp only [hle, ↓reduceIte, min_eq_right (le_of_not_ge hle), Nat.and_zero, Nat.xor_zero]

/-- Periodic bitmask of multiples of `p` for `0 <= u < 48 + p`. -/
def patMul (p : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | u + 1, acc =>
        let acc' := if u % p = 0 then acc ||| ((1 : ℕ) <<< u) else acc
        go u acc'
  go (48 + p) 0

private theorem patMul_go_bit (p : ℕ) : ∀ (m acc u : ℕ),
    (patMul.go p m acc).testBit u = (acc.testBit u || (decide (u < m) && decide (u % p = 0))) := by
  intro m
  induction m with
  | zero => intro acc u; simp [patMul.go]
  | succ m ih =>
    intro acc u
    simp only [patMul.go]
    rw [ih]
    by_cases hm : m % p = 0
    · simp only [hm, ↓reduceIte, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hu : u = m
      · subst hu; simp [hm]
      · have hiff : (u < m + 1) ↔ (u < m) := by omega
        have hne : m ≠ u := fun h => hu h.symm
        simp [hne, hiff]
    · simp only [hm, ↓reduceIte]
      by_cases hu : u = m
      · subst hu; simp [hm]
      · have hiff : (u < m + 1) ↔ (u < m) := by omega
        simp [hiff]

theorem patMul_testBit (p u : ℕ) :
    (patMul p).testBit u = (decide (u < 48 + p) && decide (u % p = 0)) := by
  simpa [patMul] using patMul_go_bit p (48 + p) 0 u

private theorem patMul_go_lt (p : ℕ) : ∀ (m acc : ℕ), m ≤ 96 → acc < 2 ^ 96 → patMul.go p m acc < 2 ^ 96 := by
  intro m
  induction m with
  | zero => intro acc _ ha; exact ha
  | succ m ih =>
    intro acc hm ha
    simp only [patMul.go]
    apply ih _ (by omega)
    split_ifs
    · apply Nat.or_lt_two_pow ha
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    · exact ha

theorem patMul_lt {p : ℕ} (hp : p ≤ 47) : patMul p < 2 ^ 96 :=
  patMul_go_lt p (48 + p) 0 (by omega) (by decide)

/-- Conditional 96-bit lane right-shift by `2^k` controlled by bit `k` of `r`. -/
def stepBarrel (ones k r x : ℕ) : ℕ :=
  let b := (r >>> k) &&& ones
  let sel := (b <<< 96) - b
  x ^^^ ((x ^^^ (x >>> ((1 : ℕ) <<< k))) &&& sel)

def shiftByRem (ones : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, r, x => shiftByRem ones k r (stepBarrel ones k r x)

private theorem shiftByRem_spec {n : ℕ} (rFun : ℕ → ℕ) (hr : ∀ i < n, rFun i < 2 ^ 96) :
    ∀ (bits : ℕ), bits ≤ 6 → ∀ (x : ℕ) (s : ℕ → ℕ) (f : ℕ → ℕ → Bool),
      (∀ i < n, ∀ j, j < 96 - s i → x.testBit (96 * i + j) = f i (j + s i)) →
      ∀ i < n, ∀ j, j < 96 - (s i + rFun i % 2 ^ bits) →
        (shiftByRem (word (2 ^ 96) n (fun _ => 1)) bits (word (2 ^ 96) n rFun) x).testBit (96 * i + j) =
          f i (j + (s i + rFun i % 2 ^ bits)) := by
  intro bits
  induction bits with
  | zero =>
    intro _ x s f hx i hi j hj
    simp only [pow_zero, Nat.mod_one, Nat.add_zero] at hj ⊢
    exact hx i hi j hj
  | succ k ih =>
    intro hbits x s f hx i hi j hj
    let ones := word (2 ^ 96) n (fun _ => 1)
    let r := word (2 ^ 96) n rFun
    let d := (1 : ℕ) <<< k
    have hd : d = 2 ^ k := by dsimp [d]; rw [Nat.one_shiftLeft]
    let s' := fun idx => s idx + (if (rFun idx).testBit k then d else 0)
    have hstep : ∀ idx < n, ∀ jj, jj < 96 - s' idx →
        (stepBarrel ones k r x).testBit (96 * idx + jj) = f idx (jj + s' idx) := by
      intro idx hidx jj hjj
      have hjj96 : jj < 96 := by omega
      have hb_word : (r >>> k) &&& ones = word (2 ^ 96) n (fun u => if (rFun u).testBit k then 1 else 0) := by
        have h1 : ones = word (2 ^ 96) n (fun _ => 2 ^ 1 - 1) := rfl
        rw [h1, word_shr_and (w := 96) (by decide) (by omega) rFun hr]
        apply word_congr
        intro u _
        rw [Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
        have hmod2 : ((rFun u) / 2 ^ k) % 2 = 0 ∨ ((rFun u) / 2 ^ k) % 2 = 1 := by omega
        rcases hmod2 with h0 | h1'
        · simp [h0]
        · simp [h1']
      have hsel_word : (((r >>> k) &&& ones) <<< 96) - ((r >>> k) &&& ones) =
          word (2 ^ 96) n (fun u => if (rFun u).testBit k then 2 ^ 96 - 1 else 0) := by
        rw [hb_word, Nat.shiftLeft_eq, word_mul_right, word_sub]
        · apply word_congr; intro u _; split_ifs <;> simp
        · intro u _; split_ifs <;> omega
      have hsel_lt : ∀ u < n, (if (rFun u).testBit k then 2 ^ 96 - 1 else 0) < 2 ^ 96 := fun u _ => by
        split_ifs <;> decide
      have hsel_bit : ((((r >>> k) &&& ones) <<< 96) - ((r >>> k) &&& ones)).testBit (96 * idx + jj) =
          (rFun idx).testBit k := by
        rw [hsel_word, word_testBit _ hsel_lt hidx hjj96]
        cases (rFun idx).testBit k
        · simp
        · rw [ite_eq_left rfl, Nat.testBit_two_pow_sub_one]; simp [hjj96]
      unfold stepBarrel
      dsimp only
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hsel_bit]
      dsimp [s'] at hjj ⊢
      cases hbit : (rFun idx).testBit k
      · simp only [Bool.and_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hx idx hidx jj (by simpa [hbit] using hjj)
      · simp only [Bool.and_true, ↓reduceIte]
        have hxor (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> decide
        rw [hxor]
        have hpos : (1 <<< k) + (96 * idx + jj) = 96 * idx + (jj + d) := by dsimp [d]; omega
        rw [hpos]
        have hlt' : jj + d < 96 - s idx := by simp only [hbit, ↓reduceIte] at hjj; omega
        rw [hx idx hidx (jj + d) hlt']
        congr 1; omega
    have hmod : rFun i % 2 ^ (k + 1) = rFun i % 2 ^ k + (if (rFun i).testBit k then 2 ^ k else 0) := by
      rw [Nat.mod_pow_succ, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
      have h01 : (rFun i / 2 ^ k) % 2 = 0 ∨ (rFun i / 2 ^ k) % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsi : s' i + rFun i % 2 ^ k = s i + rFun i % 2 ^ (k + 1) := by
      dsimp [s']; rw [hd, hmod]; omega
    simp only [shiftByRem]
    have hrec := ih (by omega) (stepBarrel ones k r x) s' f hstep i hi j (by rw [hsi]; exact hj)
    rwa [hsi] at hrec

theorem shiftByRem_pat {n p bits : ℕ} (hp : 0 < p) (hp47 : p ≤ 47) (hbits : bits ≤ 6)
    (hp_lt : p ≤ 2 ^ bits) (lo : ℕ → ℕ) :
    let ones := word (2 ^ 96) n (fun _ => 1)
    let r := word (2 ^ 96) n (fun i => lo i % p)
    let pat := word (2 ^ 96) n (fun _ => patMul p)
    ∀ i < n, ∀ j < 48,
      (shiftByRem ones bits r pat).testBit (96 * i + j) = decide ((lo i + j) % p = 0) := by
  intro ones r pat i hi j hj
  have hr : ∀ u < n, lo u % p < 2 ^ 96 := fun u _ =>
    lt_trans (Nat.mod_lt _ hp) (by omega)
  have hpat_lt : ∀ u < n, patMul p < 2 ^ 96 := fun _ _ => patMul_lt hp47
  have hinit : ∀ u < n, ∀ t, t < 96 - 0 →
      pat.testBit (96 * u + t) = (decide (t < 48 + p) && decide (t % p = 0)) := by
    intro u hu t ht
    rw [word_testBit _ hpat_lt hu (by omega), patMul_testBit]
  have hrmod : lo i % p % 2 ^ bits = lo i % p :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hp) hp_lt)
  have hjbd : j < 96 - (0 + lo i % p % 2 ^ bits) := by
    rw [hrmod]
    have := Nat.mod_lt (lo i) hp
    omega
  have h := shiftByRem_spec (fun u => lo u % p) hr bits hbits pat (fun _ => 0)
    (fun _ t => decide (t < 48 + p) && decide (t % p = 0)) hinit i hi j hjbd
  rw [h, hrmod, Nat.zero_add]
  have hlt : j + lo i % p < 48 + p := by have := Nat.mod_lt (lo i) hp; omega
  have hmod_eq : (j + lo i % p) % p = (lo i + j) % p := by
    rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp [hlt, hmod_eq]

/-- Conditional 96-bit lane left-shift by `2^k` controlled by bit `k` of `w`. -/
def stepShl (ones k w x : ℕ) : ℕ :=
  let b := (w >>> k) &&& ones
  let sel := (b <<< 96) - b
  x ^^^ ((x ^^^ (x <<< ((1 : ℕ) <<< k))) &&& sel)

def shlPow (ones : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => shlPow ones k w (stepShl ones k w x)

def widthMask56 (ones w : ℕ) : ℕ := shlPow ones 6 w ones - ones

private theorem word_shl_lane {w n s : ℕ} (f : ℕ → ℕ) (_hf : ∀ i < n, f i * 2 ^ s < 2 ^ w) :
    (word (2 ^ w) n f) <<< s = word (2 ^ w) n (fun i => f i * 2 ^ s) := by
  rw [Nat.shiftLeft_eq, word_mul_right]

private theorem shlPow_spec {n : ℕ} (wFun : ℕ → ℕ) (hw : ∀ i < n, wFun i ≤ 56) :
    ∀ (bits : ℕ), bits ≤ 6 → ∀ (s : ℕ → ℕ),
      (∀ i < n, s i + wFun i % 2 ^ bits ≤ 56) →
      shlPow (word (2 ^ 96) n (fun _ => 1)) bits (word (2 ^ 96) n wFun)
        (word (2 ^ 96) n (fun i => 2 ^ s i)) =
      word (2 ^ 96) n (fun i => 2 ^ (s i + wFun i % 2 ^ bits)) := by
  intro bits
  induction bits with
  | zero =>
    intro _ s _
    simp only [shlPow, pow_zero, Nat.mod_one, Nat.add_zero]
  | succ k ih =>
    intro hbits s hs
    let ones := word (2 ^ 96) n (fun _ => 1)
    let w := word (2 ^ 96) n wFun
    let x := word (2 ^ 96) n (fun i => 2 ^ s i)
    let d := 2 ^ k
    have hd_le : d ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 5)
    have hsi_le : ∀ i < n, s i ≤ 56 := fun i hi => by have := hs i hi; omega
    have hw96 : ∀ i < n, wFun i < 2 ^ 96 := fun i hi => lt_of_le_of_lt (hw i hi) (by decide)
    have hx_lt : ∀ i < n, 2 ^ s i < 2 ^ 96 := fun i hi =>
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by have := hsi_le i hi; omega)
    have hxshl_lt : ∀ i < n, 2 ^ s i * 2 ^ d < 2 ^ 96 := fun i hi => by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by have := hsi_le i hi; omega)
    have hxshl : x <<< ((1 : ℕ) <<< k) = word (2 ^ 96) n (fun i => 2 ^ (s i + d)) := by
      rw [Nat.one_shiftLeft]
      change x <<< d = _
      rw [word_shl_lane (fun i => 2 ^ s i) hxshl_lt]
      apply word_congr; intro i _; rw [← pow_add]
    have hb_word : (w >>> k) &&& ones = word (2 ^ 96) n (fun u => if (wFun u).testBit k then 1 else 0) := by
      have h1 : ones = word (2 ^ 96) n (fun _ => 2 ^ 1 - 1) := rfl
      rw [h1, word_shr_and (w := 96) (by decide) (by omega) wFun hw96]
      apply word_congr
      intro u _
      rw [Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
      have h01 : (wFun u / 2 ^ k) % 2 = 0 ∨ (wFun u / 2 ^ k) % 2 = 1 := by omega
      rcases h01 with h0 | h1'
      · simp [h0]
      · simp [h1']
    have hsel_word : (((w >>> k) &&& ones) <<< 96) - ((w >>> k) &&& ones) =
        word (2 ^ 96) n (fun u => if (wFun u).testBit k then 2 ^ 96 - 1 else 0) := by
      rw [hb_word, Nat.shiftLeft_eq, word_mul_right, word_sub]
      · apply word_congr; intro u _; split_ifs <;> simp
      · intro u _; split_ifs <;> omega
    have hsel_lt : ∀ u < n, (if (wFun u).testBit k then 2 ^ 96 - 1 else 0) < 2 ^ 96 := fun u _ => by
      split_ifs <;> decide
    have hxd_lt : ∀ i < n, 2 ^ (s i + d) < 2 ^ 96 := fun i hi =>
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by have := hsi_le i hi; omega)
    let s' := fun i => s i + if (wFun i).testBit k then d else 0
    have hstep : stepShl ones k w x = word (2 ^ 96) n (fun i => 2 ^ s' i) := by
      unfold stepShl
      dsimp only
      rw [hxshl, hsel_word, word_xor (by decide) _ _ hx_lt hxd_lt,
        word_and (by decide) _ _ (fun i hi => Nat.xor_lt_two_pow (hx_lt i hi) (hxd_lt i hi)) hsel_lt,
        word_xor (by decide) _ _ hx_lt (fun i hi => lt_of_le_of_lt Nat.and_le_right (hsel_lt i hi))]
      apply word_congr
      intro i hi
      dsimp [s']
      cases hbit : (wFun i).testBit k
      · simp [Nat.and_zero]
      · simp only [↓reduceIte]
        have hmask : (2 ^ s i ^^^ 2 ^ (s i + d)) &&& (2 ^ 96 - 1) = 2 ^ s i ^^^ 2 ^ (s i + d) := by
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (hx_lt i hi) (hxd_lt i hi))]
        rw [show (79228162514264337593543950335 : ℕ) = 2 ^ 96 - 1 by decide,
          hmask, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hmod : ∀ i, wFun i % 2 ^ (k + 1) = wFun i % 2 ^ k + (if (wFun i).testBit k then d else 0) := by
      intro i
      rw [Nat.mod_pow_succ, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
      have h01 : (wFun i / 2 ^ k) % 2 = 0 ∨ (wFun i / 2 ^ k) % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · simp [d, h0]
      · simp [d, h1]
    have hs' : ∀ i < n, s' i + wFun i % 2 ^ k ≤ 56 := fun i hi => by
      dsimp [s']; have := hs i hi; rw [hmod i] at this; omega
    simp only [shlPow]
    rw [hstep, ih (by omega) s' hs']
    apply word_congr
    intro i _
    dsimp [s']; rw [hmod i]; congr 1; omega

theorem widthMask56_spec {n : ℕ} (wFun : ℕ → ℕ) (hw : ∀ i < n, wFun i ≤ 56) :
    let ones := word (2 ^ 96) n (fun _ => 1)
    widthMask56 ones (word (2 ^ 96) n wFun) = word (2 ^ 96) n (fun i => 2 ^ wFun i - 1) := by
  intro ones
  unfold widthMask56
  have hones : ones = word (2 ^ 96) n (fun _ => 2 ^ 0) := rfl
  have hmod : ∀ i < n, wFun i % 2 ^ 6 = wFun i := fun i hi =>
    Nat.mod_eq_of_lt (lt_of_le_of_lt (hw i hi) (by decide))
  have hs : ∀ i < n, 0 + wFun i % 2 ^ 6 ≤ 56 := fun i hi => by rw [hmod i hi, Nat.zero_add]; exact hw i hi
  conv_lhs => arg 1; arg 4; rw [hones]
  rw [shlPow_spec wFun hw 6 le_rfl (fun _ => 0) hs, word_sub]
  · apply word_congr; intro i hi; rw [Nat.zero_add, hmod i hi]
  · intro i _; exact Nat.one_le_two_pow

/-- 56-bit SWAR popcount in 96-bit lanes with clean 56-bit masking at each reduction step. -/
def pop56 (m1 m2 m4 m8 mask56 x : ℕ) : ℕ :=
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x4 := ((x2 &&& mask56) + ((x2 >>> 4) &&& mask56)) &&& m4
  let x8 := x4 + ((x4 >>> 8) &&& mask56)
  let x16 := x8 + ((x8 >>> 16) &&& mask56)
  (x16 + ((x16 >>> 32) &&& mask56)) &&& m8

def pop56Scalar (v : ℕ) : ℕ :=
  let v1 := (v &&& 0x55555555555555) + ((v >>> 1) &&& 0x55555555555555)
  let v2 := (v1 &&& 0x33333333333333) + ((v1 >>> 2) &&& 0x33333333333333)
  let v4 := ((v2 &&& 0xffffffffffffff) + ((v2 >>> 4) &&& 0xffffffffffffff)) &&& 0x0f0f0f0f0f0f0f
  let v8 := v4 + ((v4 >>> 8) &&& 0xffffffffffffff)
  let v16 := v8 + ((v8 >>> 16) &&& 0xffffffffffffff)
  (v16 + ((v16 >>> 32) &&& 0xffffffffffffff)) &&& 0x7f

private def pop8Scalar (b : ℕ) : ℕ :=
  let b1 := (b &&& 0x55) + ((b >>> 1) &&& 0x55)
  let b2 := (b1 &&& 0x33) + ((b1 >>> 2) &&& 0x33)
  (b2 + (b2 >>> 4)) &&& 0x0f

private theorem pop8_spec : ∀ b : Fin 256,
    pop8Scalar b.val = ((range 8).filter (fun j => b.val.testBit j)).card := by
  decide +kernel

private theorem pop8_le (b : Fin 256) : pop8Scalar b.val ≤ 8 := by
  rw [pop8_spec]
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem pop56Scalar_v4 (v : ℕ) (hv : v < 2 ^ 56) :
    let v1 := (v &&& 0x55555555555555) + ((v >>> 1) &&& 0x55555555555555)
    let v2 := (v1 &&& 0x33333333333333) + ((v1 >>> 2) &&& 0x33333333333333)
    ((v2 &&& 0xffffffffffffff) + ((v2 >>> 4) &&& 0xffffffffffffff)) &&& 0x0f0f0f0f0f0f0f =
      word (2 ^ 8) 7 (fun k => pop8Scalar ((v >>> (8 * k)) % 256)) := by
  -- Express v = word (2^8) 7 (fun k => (v >>> (8*k)) % 256) and push bitwise ops into each 8-bit byte!
  have hv_word : v = word (2 ^ 8) 7 (fun k => (v >>> (8 * k)) % 256) := by
    apply word_eq_of_testBit (w := 8) (by decide) _ (fun k _ => Nat.mod_lt _ (by decide))
    · intro k hk j hj
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [hj]
    · intro t ht
      exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have h55 : (0x55555555555555 : ℕ) = word (2 ^ 8) 7 (fun _ => 0x55) := by decide
  have h33 : (0x33333333333333 : ℕ) = word (2 ^ 8) 7 (fun _ => 0x33) := by decide
  have h0f : (0x0f0f0f0f0f0f0f : ℕ) = word (2 ^ 8) 7 (fun _ => 0x0f) := by decide
  have hff : (0xffffffffffffff : ℕ) = word (2 ^ 8) 7 (fun _ => 2 ^ 8 - 1) := by decide
  let byte := fun k => (v >>> (8 * k)) % 256
  have hb_lt : ∀ k < 7, byte k < 256 := fun k _ => Nat.mod_lt _ (by decide)
  have hb1 : ((v &&& 0x55555555555555) + ((v >>> 1) &&& 0x55555555555555)) =
      word (2 ^ 8) 7 (fun k => (byte k &&& 0x55) + ((byte k >>> 1) &&& 0x55)) := by
    have ha : v &&& 0x55555555555555 = word (2 ^ 8) 7 (fun k => byte k &&& 0x55) := by
      rw [hv_word, h55, word_and (by decide) _ _ hb_lt (fun _ _ => by decide)]
    have hb : (v >>> 1) &&& 0x55555555555555 = word (2 ^ 8) 7 (fun k => (byte k >>> 1) &&& 0x55) := by
      have hmask : (0x55555555555555 : ℕ) = (0x7f7f7f7f7f7f7f : ℕ) &&& 0x55555555555555 := by decide
      have h7f : (0x7f7f7f7f7f7f7f : ℕ) = word (2 ^ 8) 7 (fun _ => 2 ^ 7 - 1) := by decide
      rw [hmask, ← Nat.and_assoc, hv_word, h7f,
        word_shr_and (w := 8) (by decide) (by decide) byte hb_lt,
        h55, word_and (by decide) _ _ (fun k _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (fun _ _ => by decide)]
      apply word_congr; intro k hk
      have hlt : byte k >>> 1 < 2 ^ 7 := by
        rw [Nat.shiftRight_eq_div_pow]; have := hb_lt k hk; omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [ha, hb, word_add]
  have hb1_lt : ∀ k < 7, (byte k &&& 0x55) + ((byte k >>> 1) &&& 0x55) < 256 := fun k _ => by
    have h1 : (byte k &&& 0x55) ≤ 0x55 := Nat.and_le_right
    have h2 : ((byte k >>> 1) &&& 0x55) ≤ 0x55 := Nat.and_le_right
    omega
  let b1 := fun k => (byte k &&& 0x55) + ((byte k >>> 1) &&& 0x55)
  have hb2 : ((word (2 ^ 8) 7 b1 &&& 0x33333333333333) + ((word (2 ^ 8) 7 b1 >>> 2) &&& 0x33333333333333)) =
      word (2 ^ 8) 7 (fun k => (b1 k &&& 0x33) + ((b1 k >>> 2) &&& 0x33)) := by
    have ha : word (2 ^ 8) 7 b1 &&& 0x33333333333333 = word (2 ^ 8) 7 (fun k => b1 k &&& 0x33) := by
      rw [h33, word_and (by decide) _ _ hb1_lt (fun _ _ => by decide)]
    have hb : (word (2 ^ 8) 7 b1 >>> 2) &&& 0x33333333333333 = word (2 ^ 8) 7 (fun k => (b1 k >>> 2) &&& 0x33) := by
      have hmask : (0x33333333333333 : ℕ) = (0x3f3f3f3f3f3f3f : ℕ) &&& 0x33333333333333 := by decide
      have h3f : (0x3f3f3f3f3f3f3f : ℕ) = word (2 ^ 8) 7 (fun _ => 2 ^ 6 - 1) := by decide
      rw [hmask, ← Nat.and_assoc, h3f,
        word_shr_and (w := 8) (by decide) (by decide) b1 hb1_lt,
        h33, word_and (by decide) _ _ (fun k _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (fun _ _ => by decide)]
      apply word_congr; intro k hk
      have hlt : b1 k >>> 2 < 2 ^ 6 := by
        rw [Nat.shiftRight_eq_div_pow]; have := hb1_lt k hk; dsimp [b1]; omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [ha, hb, word_add]
  let b2 := fun k => (b1 k &&& 0x33) + ((b1 k >>> 2) &&& 0x33)
  have hb2_lt : ∀ k < 7, b2 k < 256 := fun k _ => by
    have h1 : (b1 k &&& 0x33) ≤ 0x33 := Nat.and_le_right
    have h2 : ((b1 k >>> 2) &&& 0x33) ≤ 0x33 := Nat.and_le_right
    dsimp [b2]; omega
  have hb2_le : ∀ k < 7, b2 k ≤ 0x66 := fun k _ => by
    have h1 : (b1 k &&& 0x33) ≤ 0x33 := Nat.and_le_right
    have h2 : ((b1 k >>> 2) &&& 0x33) ≤ 0x33 := Nat.and_le_right
    dsimp [b2]; omega
  dsimp only
  rw [hb1, hb2]
  have hlo : word (2 ^ 8) 7 b2 &&& 0xffffffffffffff = word (2 ^ 8) 7 b2 := by
    rw [hff, word_and (by decide) _ _ hb2_lt (fun _ _ => by decide)]
    apply word_congr; intro k hk
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hb2_lt k hk)]
  have hbyte4 : (((word (2 ^ 8) 7 b2 &&& 0xffffffffffffff) + ((word (2 ^ 8) 7 b2 >>> 4) &&& 0xffffffffffffff)) &&&
      0x0f0f0f0f0f0f0f) = word (2 ^ 8) 7 (fun k => (b2 k + (b2 k >>> 4)) &&& 0x0f) := by
    rw [hlo]
    have hshr4 : (word (2 ^ 8) 7 b2 >>> 4) &&& 0xffffffffffffff =
        word (2 ^ 8) 7 (fun k => (b2 k >>> 4) + (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0)) := by
      have hlt_s : ∀ k < 7, (b2 k >>> 4) + (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0) < 2 ^ 8 := fun k hk => by
        have h1 : b2 k >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; have := hb2_lt k hk; omega
        split_ifs
        · have : b2 (k + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
          omega
        · omega
      apply word_eq_of_testBit (w := 8) (by decide) _ hlt_s
      · intro k hk j hj
        rw [Nat.testBit_and, Nat.testBit_shiftRight, hff, word_testBit _ (fun _ _ => by decide) hk hj,
          Nat.testBit_two_pow_sub_one]
        simp only [hj, decide_true, Bool.and_true]
        have h1 : b2 k >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; have := hb2_lt k hk; omega
        by_cases hj4 : j < 4
        · have heq : 4 + (8 * k + j) = 8 * k + (j + 4) := by omega
          rw [heq, word_testBit b2 hb2_lt hk (by omega)]
          have hdisj : ((b2 k >>> 4) + (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0)).testBit j =
              (b2 k >>> 4).testBit j := by
            have hmul : (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0) =
                2 ^ 4 * (if k + 1 < 7 then b2 (k + 1) % 16 else 0) := by split_ifs <;> ring
            rw [hmul, testBit_add_two_pow_mul_of_lt h1 hj4]
          rw [hdisj, Nat.testBit_shiftRight, Nat.add_comm]
        · have hmul : (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0) =
              2 ^ 4 * (if k + 1 < 7 then b2 (k + 1) % 16 else 0) := by split_ifs <;> ring
          rw [hmul, testBit_add_two_pow_mul_of_ge h1 (by omega)]
          by_cases hk1 : k + 1 < 7
          · simp only [hk1, ↓reduceIte, show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
            have heq : 4 + (8 * k + j) = 8 * (k + 1) + (j - 4) := by omega
            rw [heq, word_testBit b2 hb2_lt hk1 (by omega)]
            simp [show j - 4 < 4 by omega]
          · simp only [hk1, ↓reduceIte, Nat.zero_testBit]
            exact high_bit b2 hb2_lt (by omega)
      · intro t ht
        rw [Nat.testBit_and, hff, high_bit _ (fun _ _ => by decide) ht, Bool.and_false]
    rw [hshr4, word_add, h0f]
    have hsum_lt : ∀ k < 7, b2 k + ((b2 k >>> 4) + (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0)) < 2 ^ 8 := by
      intro k hk
      have h1 := hb2_le k hk
      have h2 : b2 k >>> 4 ≤ 6 := by rw [Nat.shiftRight_eq_div_pow]; omega
      split_ifs with hk1
      · have h3 := hb2_le (k + 1) hk1
        have h4 : b2 (k + 1) % 16 ≤ 6 := by
          dsimp [b2]
          have h16_eq : (16 : ℕ) = 2 ^ 4 := by decide
          have hmod_and (x : ℕ) : (x &&& 0x33) % 16 ≤ 3 := by
            have : (x &&& 0x33) % 2 ^ 4 = (x % 2 ^ 4) &&& 3 := by
              apply Nat.eq_of_testBit_eq; intro u
              rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
              by_cases hu : u < 4
              · simp only [hu, decide_true, Bool.true_and]
                interval_cases u <;> cases x.testBit _ <;> decide
              · simp [hu]
            rw [h16_eq, this]; exact Nat.and_le_right
          have ha := hmod_and (b1 (k + 1))
          have hb := hmod_and (b1 (k + 1) >>> 2)
          omega
        omega
      · omega
    rw [word_and (by decide) _ _ hsum_lt (fun _ _ => by decide)]
    apply word_congr
    intro k hk
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 4), Nat.and_two_pow_sub_one_eq_mod (n := 4)]
    have : (b2 k + ((b2 k >>> 4) + (if k + 1 < 7 then (b2 (k + 1) % 16) * 16 else 0))) =
        (b2 k + (b2 k >>> 4)) + 16 * (if k + 1 < 7 then b2 (k + 1) % 16 else 0) := by
      split_ifs <;> ring
    rw [this, Nat.add_mul_mod_self_left]
  exact hbyte4

private theorem byte_pack7_shr (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) :
    let w := a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6)))))
    w < 2 ^ 56 ∧
    w >>> 8 = a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6)))) ∧
    w >>> 16 = a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))) ∧
    w >>> 32 = a4 + 256 * (a5 + 256 * a6) := by
  intro w
  have step (u v : ℕ) (hu : u < 256) : (u + 256 * v) / 256 = v := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu, Nat.zero_add]
  have hlt1 : a5 + 256 * a6 < 2 ^ 16 := by omega
  have hlt2 : a4 + 256 * (a5 + 256 * a6) < 2 ^ 24 := by omega
  have hlt3 : a3 + 256 * (a4 + 256 * (a5 + 256 * a6)) < 2 ^ 32 := by omega
  have hlt4 : a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))) < 2 ^ 40 := by omega
  have hlt5 : a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6)))) < 2 ^ 48 := by omega
  have hw_lt : w < 2 ^ 56 := by dsimp [w]; omega
  have hshr8 : w >>> 8 = a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6)))) := by
    dsimp [w]; rw [Nat.shiftRight_eq_div_pow]; exact step a0 _ h0
  have hshr16 : w >>> 16 = a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))) := by
    rw [show (16 : ℕ) = 8 + 8 by decide, Nat.shiftRight_add, hshr8, Nat.shiftRight_eq_div_pow]
    exact step a1 _ h1
  have hshr32 : w >>> 32 = a4 + 256 * (a5 + 256 * a6) := by
    rw [show (32 : ℕ) = 16 + 8 + 8 by decide, Nat.shiftRight_add, Nat.shiftRight_add, hshr16,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, step a2 _ h2, step a3 _ h3]
  exact ⟨hw_lt, hshr8, hshr16, hshr32⟩

private def p7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : ℕ :=
  a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6)))))

private theorem pack_add_step {a b x y z : ℕ} (h : x + y = z) :
    (a + 256 * x) + (b + 256 * y) = (a + b) + 256 * z := by
  rw [← h]; ring

private theorem p7_add (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ) :
    p7 a0 a1 a2 a3 a4 a5 a6 + p7 b0 b1 b2 b3 b4 b5 b6 =
    p7 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) := by
  unfold p7
  apply pack_add_step; apply pack_add_step; apply pack_add_step
  apply pack_add_step; apply pack_add_step; apply pack_add_step; rfl

private theorem p7_lt (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) :
    p7 a0 a1 a2 a3 a4 a5 a6 < 2 ^ 56 := by
  exact (byte_pack7_shr a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6).1

private theorem p7_shr8 (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) :
    p7 a0 a1 a2 a3 a4 a5 a6 >>> 8 = p7 a1 a2 a3 a4 a5 a6 0 := by
  have h := (byte_pack7_shr a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6).2.1
  unfold p7; simpa only [Nat.mul_zero, Nat.add_zero] using h

private theorem p7_shr16 (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) :
    p7 a0 a1 a2 a3 a4 a5 a6 >>> 16 = p7 a2 a3 a4 a5 a6 0 0 := by
  have h := (byte_pack7_shr a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6).2.2.1
  unfold p7; simpa only [Nat.mul_zero, Nat.add_zero] using h

private theorem p7_shr32 (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) :
    p7 a0 a1 a2 a3 a4 a5 a6 >>> 32 = p7 a4 a5 a6 0 0 0 0 := by
  have h := (byte_pack7_shr a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6).2.2.2
  unfold p7; simpa only [Nat.mul_zero, Nat.add_zero] using h

private theorem p7_mod128 (a0 a1 a2 a3 a4 a5 a6 : ℕ) (ha : a0 < 128) :
    p7 a0 a1 a2 a3 a4 a5 a6 % 128 = a0 := by
  unfold p7
  set tail := a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))))
  have heq : a0 + 256 * tail = a0 + 128 * (2 * tail) := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem pop56_fold7 (d0 d1 d2 d3 d4 d5 d6 : ℕ)
    (h0 : d0 ≤ 8) (h1 : d1 ≤ 8) (h2 : d2 ≤ 8) (h3 : d3 ≤ 8)
    (h4 : d4 ≤ 8) (h5 : d5 ≤ 8) (h6 : d6 ≤ 8) :
    let v4 := p7 d0 d1 d2 d3 d4 d5 d6
    let v8 := v4 + ((v4 >>> 8) &&& 0xffffffffffffff)
    let v16 := v8 + ((v8 >>> 16) &&& 0xffffffffffffff)
    (v16 + ((v16 >>> 32) &&& 0xffffffffffffff)) &&& 0x7f = d0 + d1 + d2 + d3 + d4 + d5 + d6 := by
  dsimp only
  have hm56 (x : ℕ) (hx : x < 2 ^ 56) : x &&& 0xffffffffffffff = x := by
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 56), Nat.mod_eq_of_lt hx]
  rw [p7_shr8 d0 d1 d2 d3 d4 d5 d6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    hm56 _ (p7_lt _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)),
    p7_add]
  rw [p7_shr16 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    hm56 _ (p7_lt _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)),
    p7_add]
  rw [p7_shr32 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    hm56 _ (p7_lt _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)),
    p7_add, Nat.and_two_pow_sub_one_eq_mod (n := 7), show (2 : ℕ) ^ 7 = 128 by decide,
    p7_mod128 _ _ _ _ _ _ _ (by omega)]
  omega

theorem pop56Scalar_spec (v : ℕ) (hv : v < 2 ^ 56) :
    pop56Scalar v = ((range 56).filter (fun j => v.testBit j)).card := by
  let c := fun k => pop8Scalar ((v >>> (8 * k)) % 256)
  have hc : ∀ k < 7, c k ≤ 8 := fun k _ => pop8_le ⟨(v >>> (8 * k)) % 256, Nat.mod_lt _ (by decide)⟩
  have hw7 : word (2 ^ 8) 7 c = p7 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
    unfold p7; simp [word, Finset.sum_range_succ]; ring
  have hsum : pop56Scalar v = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 := by
    unfold pop56Scalar; dsimp only; rw [pop56Scalar_v4 v hv, hw7]
    exact pop56_fold7 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
      (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide))
      (hc 4 (by decide)) (hc 5 (by decide)) (hc 6 (by decide))
  rw [hsum]
  have hbyte (k : ℕ) : c k = ((range 8).filter (fun j => v.testBit (8 * k + j))).card := by
    dsimp [c]
    rw [pop8_spec ⟨(v >>> (8 * k)) % 256, Nat.mod_lt _ (by decide)⟩]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have h256 : (256 : ℕ) = 2 ^ 8 := by decide
    constructor <;> rintro ⟨hj, hb⟩
    · refine ⟨hj, ?_⟩
      rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hb
      simpa [hj] using hb
    · refine ⟨hj, ?_⟩
      rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simpa [hj] using hb
  have hsplit : ∀ m : ℕ, ((range (8 * (m + 1))).filter (fun j => v.testBit j)).card =
      ((range (8 * m)).filter (fun j => v.testBit j)).card +
      ((range 8).filter (fun j => v.testBit (8 * m + j))).card := by
    intro m
    rw [show 8 * (m + 1) = 8 * m + 8 by omega, Finset.range_add, Finset.filter_union,
      Finset.card_union_of_disjoint]
    · congr 1
      rw [Finset.filter_map, Finset.card_map]
      rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map] at hx1 hx2
      obtain ⟨⟨y, _, hy⟩, _⟩ := hx2
      change 8 * m + y = x at hy
      omega
  have h56 : ((range 56).filter (fun j => v.testBit j)).card =
      c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 := by
    rw [show (56 : ℕ) = 8 * 7 by decide, hsplit 6, hsplit 5, hsplit 4, hsplit 3, hsplit 2, hsplit 1,
      show 8 * 1 = 8 * 0 + 8 by decide, hsplit 0]
    have hb0 : ((range 8).filter (fun j => v.testBit j)).card = c 0 := by
      have h := hbyte 0; simp only [Nat.mul_zero, zero_add] at h; exact h.symm
    have hb1 : ((range 8).filter (fun j => v.testBit (8 + j))).card = c 1 := by
      have h := hbyte 1; simp only [Nat.mul_one] at h; exact h.symm
    simp only [Nat.mul_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add]
    rw [hb0, hb1, ← hbyte 2, ← hbyte 3, ← hbyte 4, ← hbyte 5, ← hbyte 6]
  exact h56.symm

theorem pop56_spec {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ 56) :
    let m1 := word (2 ^ 96) n (fun _ => 0x55555555555555)
    let m2 := word (2 ^ 96) n (fun _ => 0x33333333333333)
    let m4 := word (2 ^ 96) n (fun _ => 0x0f0f0f0f0f0f0f)
    let m8 := word (2 ^ 96) n (fun _ => 0x7f)
    let mask56 := word (2 ^ 96) n (fun _ => 0xffffffffffffff)
    pop56 m1 m2 m4 m8 mask56 (word (2 ^ 96) n f) =
      word (2 ^ 96) n (fun i => ((range 56).filter (fun j => (f i).testBit j)).card) := by
  intro m1 m2 m4 m8 mask56
  have hf96 : ∀ i < n, f i < 2 ^ 96 := fun i hi => lt_trans (hf i hi) (by decide)
  have hmask56 : mask56 = word (2 ^ 96) n (fun _ => 2 ^ 56 - 1) := rfl
  have hm_lt (c : ℕ) (hc : c < 2 ^ 96) : ∀ i < n, c < 2 ^ 96 := fun _ _ => hc
  unfold pop56
  dsimp only
  -- Step 1: x1
  have hx1_a : word (2 ^ 96) n f &&& m1 = word (2 ^ 96) n (fun i => f i &&& 0x55555555555555) :=
    word_and (by decide) _ _ hf96 (hm_lt _ (by decide))
  have hx1_b : (word (2 ^ 96) n f >>> 1) &&& m1 = word (2 ^ 96) n (fun i => (f i >>> 1) &&& 0x55555555555555) := by
    have hm : m1 = mask56 &&& m1 := by
      rw [hmask56, word_and (by decide) _ _ (hm_lt _ (by decide)) (hm_lt _ (by decide))]
      apply word_congr; intro _ _; decide
    rw [hm, ← Nat.and_assoc, hmask56, word_shr_and (w := 96) (by decide) (by decide) f hf96,
      word_and (by decide) _ _ (fun i _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (hm_lt _ (by decide))]
    apply word_congr; intro i hi
    have hlt : f i >>> 1 < 2 ^ 56 := by rw [Nat.shiftRight_eq_div_pow]; have := hf i hi; omega
    rw [Nat.mod_eq_of_lt hlt]
  let f1 := fun i => (f i &&& 0x55555555555555) + ((f i >>> 1) &&& 0x55555555555555)
  have hf1_lt : ∀ i < n, f1 i < 2 ^ 56 := fun i _ => by
    have h1 : f i &&& 0x55555555555555 ≤ 0x55555555555555 := Nat.and_le_right
    have h2 : (f i >>> 1) &&& 0x55555555555555 ≤ 0x55555555555555 := Nat.and_le_right
    dsimp [f1]; omega
  have hf1_96 : ∀ i < n, f1 i < 2 ^ 96 := fun i hi => lt_trans (hf1_lt i hi) (by decide)
  rw [hx1_a, hx1_b, word_add]
  -- Step 2: x2
  have hx2_a : word (2 ^ 96) n f1 &&& m2 = word (2 ^ 96) n (fun i => f1 i &&& 0x33333333333333) :=
    word_and (by decide) _ _ hf1_96 (hm_lt _ (by decide))
  have hx2_b : (word (2 ^ 96) n f1 >>> 2) &&& m2 = word (2 ^ 96) n (fun i => (f1 i >>> 2) &&& 0x33333333333333) := by
    have hm : m2 = mask56 &&& m2 := by
      rw [hmask56, word_and (by decide) _ _ (hm_lt _ (by decide)) (hm_lt _ (by decide))]
      apply word_congr; intro _ _; decide
    rw [hm, ← Nat.and_assoc, hmask56, word_shr_and (w := 96) (by decide) (by decide) f1 hf1_96,
      word_and (by decide) _ _ (fun i _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (hm_lt _ (by decide))]
    apply word_congr; intro i hi
    have hlt : f1 i >>> 2 < 2 ^ 56 := by rw [Nat.shiftRight_eq_div_pow]; have := hf1_lt i hi; omega
    rw [Nat.mod_eq_of_lt hlt]
  let f2 := fun i => (f1 i &&& 0x33333333333333) + ((f1 i >>> 2) &&& 0x33333333333333)
  have hf2_lt : ∀ i < n, f2 i < 2 ^ 56 := fun i _ => by
    have h1 : f1 i &&& 0x33333333333333 ≤ 0x33333333333333 := Nat.and_le_right
    have h2 : (f1 i >>> 2) &&& 0x33333333333333 ≤ 0x33333333333333 := Nat.and_le_right
    dsimp [f2]; omega
  have hf2_96 : ∀ i < n, f2 i < 2 ^ 96 := fun i hi => lt_trans (hf2_lt i hi) (by decide)
  rw [hx2_a, hx2_b, word_add]
  -- Step 3: x4
  have hx4_a : word (2 ^ 96) n f2 &&& mask56 = word (2 ^ 96) n (fun i => f2 i &&& 0xffffffffffffff) :=
    word_and (by decide) _ _ hf2_96 (hm_lt _ (by decide))
  have hx4_b : (word (2 ^ 96) n f2 >>> 4) &&& mask56 = word (2 ^ 96) n (fun i => (f2 i >>> 4) &&& 0xffffffffffffff) := by
    rw [hmask56, word_shr_and (w := 96) (by decide) (by decide) f2 hf2_96]
    apply word_congr; intro i _; rw [Nat.and_two_pow_sub_one_eq_mod (n := 56)]
  let f4 := fun i => ((f2 i &&& 0xffffffffffffff) + ((f2 i >>> 4) &&& 0xffffffffffffff)) &&& 0x0f0f0f0f0f0f0f
  have hf4_sum_96 : ∀ i < n, (f2 i &&& 0xffffffffffffff) + ((f2 i >>> 4) &&& 0xffffffffffffff) < 2 ^ 96 := fun i _ => by
    have h1 : f2 i &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
    have h2 : (f2 i >>> 4) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
    omega
  have hf4_lt : ∀ i < n, f4 i < 2 ^ 56 := fun i _ =>
    lt_of_le_of_lt Nat.and_le_right (by decide)
  have hf4_96 : ∀ i < n, f4 i < 2 ^ 96 := fun i hi => lt_trans (hf4_lt i hi) (by decide)
  rw [hx4_a, hx4_b, word_add, word_and (by decide) _ _ hf4_sum_96 (hm_lt _ (by decide))]
  -- Step 4: x8
  have hx8_b : (word (2 ^ 96) n f4 >>> 8) &&& mask56 = word (2 ^ 96) n (fun i => (f4 i >>> 8) &&& 0xffffffffffffff) := by
    rw [hmask56, word_shr_and (w := 96) (by decide) (by decide) f4 hf4_96]
    apply word_congr; intro i _; rw [Nat.and_two_pow_sub_one_eq_mod (n := 56)]
  let f8 := fun i => f4 i + ((f4 i >>> 8) &&& 0xffffffffffffff)
  have hf8_96 : ∀ i < n, f8 i < 2 ^ 96 := fun i hi => by
    have h1 := hf4_lt i hi
    have h2 : (f4 i >>> 8) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
    dsimp [f8]; omega
  rw [hx8_b, word_add]
  -- Step 5: x16
  have hx16_b : (word (2 ^ 96) n f8 >>> 16) &&& mask56 = word (2 ^ 96) n (fun i => (f8 i >>> 16) &&& 0xffffffffffffff) := by
    rw [hmask56, word_shr_and (w := 96) (by decide) (by decide) f8 hf8_96]
    apply word_congr; intro i _; rw [Nat.and_two_pow_sub_one_eq_mod (n := 56)]
  let f16 := fun i => f8 i + ((f8 i >>> 16) &&& 0xffffffffffffff)
  have hf16_96 : ∀ i < n, f16 i < 2 ^ 96 := fun i hi => by
    have h1 := hf8_96 i hi
    have h2 : (f8 i >>> 16) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
    dsimp [f16]; have : f8 i < 2 ^ 57 := by
      have := hf4_lt i hi
      have : (f4 i >>> 8) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
      dsimp [f8]; omega
    omega
  rw [hx16_b, word_add]
  -- Step 6: final >>> 32 and &&& m8
  have hx32_b : (word (2 ^ 96) n f16 >>> 32) &&& mask56 = word (2 ^ 96) n (fun i => (f16 i >>> 32) &&& 0xffffffffffffff) := by
    rw [hmask56, word_shr_and (w := 96) (by decide) (by decide) f16 hf16_96]
    apply word_congr; intro i _; rw [Nat.and_two_pow_sub_one_eq_mod (n := 56)]
  have hfin_96 : ∀ i < n, f16 i + ((f16 i >>> 32) &&& 0xffffffffffffff) < 2 ^ 96 := fun i hi => by
    have h1 : f16 i < 2 ^ 58 := by
      have h4 := hf4_lt i hi
      have h8 : f8 i < 2 ^ 57 := by
        have : (f4 i >>> 8) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
        dsimp [f8]; omega
      have : (f8 i >>> 16) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
      dsimp [f16]; omega
    have h2 : (f16 i >>> 32) &&& 0xffffffffffffff ≤ 0xffffffffffffff := Nat.and_le_right
    omega
  rw [hx32_b, word_add, word_and (by decide) _ _ hfin_96 (hm_lt _ (by decide))]
  apply word_congr
  intro i hi
  exact pop56Scalar_spec (f i) (hf i hi)

/-- General O(log n) SWAR compactor: packs `2^D` lanes of `< 2^Wout` at stride `W` (`0 < Wout ≤ W`)
into `word (2^Wout) (2^D) f`. -/
def compactMask (Wout W D k : ℕ) : ℕ :=
  let nBlocks := (1 : ℕ) <<< (D - 1 - k)
  let stride := W * ((1 : ℕ) <<< (k + 1))
  let width := Wout * ((1 : ℕ) <<< k)
  let cap := (1 : ℕ) <<< (stride * nBlocks)
  let ones := (cap - 1) / (((1 : ℕ) <<< stride) - 1)
  ones * (((1 : ℕ) <<< width) - 1)

def compactLoop (Wout W D : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | k, m :: ms, x =>
      let lo := x &&& m
      let hi := (x >>> (W * ((1 : ℕ) <<< k))) &&& m
      compactLoop Wout W D (k + 1) ms (lo ||| (hi <<< (Wout * ((1 : ℕ) <<< k))))

private theorem ones_word (s n : ℕ) (hs : 0 < s) :
    (((1 : ℕ) <<< (s * n)) - 1) / (((1 : ℕ) <<< s) - 1) = word (2 ^ s) n (fun _ => 1) := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  have hb : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have eq : word (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) + 1 = (2 ^ s) ^ n := by
    have rad : 2 ^ s - 1 + 1 = 2 ^ s := by omega
    induction n with
    | zero => simp [word]
    | succ n ih =>
      have next : word (2 ^ s) (n + 1) (fun _ => 1) = word (2 ^ s) n (fun _ => 1) + (2 ^ s) ^ n := by
        simp [word, Finset.sum_range_succ]
      rw [next, pow_succ]
      calc
        _ = (word (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) + 1) + (2 ^ s) ^ n * (2 ^ s - 1) := by ring
        _ = (2 ^ s) ^ n * (2 ^ s - 1 + 1) := by rw [ih]; ring
        _ = _ := by rw [rad]
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem compactStep_spec {Wout W D k : ℕ} (hWout : 0 < Wout) (hW : Wout ≤ W) (hk : k < D)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ D, f i < 2 ^ Wout) :
    let m := compactMask Wout W D k
    let x := word (2 ^ (W * 2 ^ k)) (2 ^ (D - k)) (fun j => word (2 ^ Wout) (2 ^ k) (fun u => f (2 ^ k * j + u)))
    let lo := x &&& m
    let hi := (x >>> (W * ((1 : ℕ) <<< k))) &&& m
    lo ||| (hi <<< (Wout * ((1 : ℕ) <<< k))) =
      word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1)))
        (fun j => word (2 ^ Wout) (2 ^ (k + 1)) (fun u => f (2 ^ (k + 1) * j + u))) := by
  intro m x lo hi
  have hWpos : 0 < W := lt_of_lt_of_le hWout hW
  have hDk : D - k = 2 * (D - (k + 1)) - (D - (k + 1)) + 1 := by omega
  have hpow_n : 2 ^ (D - k) = 2 * 2 ^ (D - (k + 1)) := by
    rw [show D - k = (D - (k + 1)) + 1 by omega, pow_succ, mul_comm]
  have hlen : D - 1 - k = D - (k + 1) := by omega
  have hpow_w : W * 2 ^ (k + 1) = W * 2 ^ k + W * 2 ^ k := by rw [pow_succ]; ring
  have h24W : Wout * 2 ^ k ≤ W * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hW
  let B := fun j => word (2 ^ Wout) (2 ^ k) (fun u => f (2 ^ k * j + u))
  have hB_lt : ∀ j < 2 ^ (D - k), B j < 2 ^ (Wout * 2 ^ k) := fun j hj => by
    rw [pow_mul]
    apply word_bound (2 ^ Wout) (2 ^ k) _
    intro u hu
    apply hf
    have hmul : 2 ^ k * j + u < 2 ^ k * (j + 1) := by rw [Nat.mul_succ]; omega
    have hj1 : j + 1 ≤ 2 ^ (D - k) := by omega
    have hpowD : 2 ^ k * 2 ^ (D - k) = 2 ^ D := by rw [← pow_add]; congr 1; omega
    have hle : 2 ^ k * (j + 1) ≤ 2 ^ k * 2 ^ (D - k) := Nat.mul_le_mul_left _ hj1
    omega
  have hB_ltW : ∀ j < 2 ^ (D - k), B j < 2 ^ (W * 2 ^ k) := fun j hj =>
    lt_of_lt_of_le (hB_lt j hj) (Nat.pow_le_pow_right (by decide : 0 < 2) h24W)
  have hx_pair : x = word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1)))
      (fun j => B (2 * j) + B (2 * j + 1) * 2 ^ (W * 2 ^ k)) := by
    apply word_eq_of_testBit (w := W * 2 ^ (k + 1)) (by positivity)
    · intro j hj
      have h0 := hB_ltW (2 * j) (by rw [hpow_n]; omega)
      have h1 := hB_ltW (2 * j + 1) (by rw [hpow_n]; omega)
      rw [hpow_w, pow_add]; nlinarith
    · intro j hj t ht
      have hj2 : 2 * j < 2 ^ (D - k) := by rw [hpow_n]; omega
      have hj21 : 2 * j + 1 < 2 ^ (D - k) := by rw [hpow_n]; omega
      by_cases ht1 : t < W * 2 ^ k
      · have heq : W * 2 ^ (k + 1) * j + t = W * 2 ^ k * (2 * j) + t := by rw [pow_succ]; ring
        rw [heq, word_testBit B hB_ltW hj2 ht1]
        rw [Nat.mul_comm (B (2 * j + 1)), testBit_add_two_pow_mul_of_lt (hB_ltW (2 * j) hj2) ht1]
      · have hge : W * 2 ^ k ≤ t := by omega
        have heq : W * 2 ^ (k + 1) * j + t = W * 2 ^ k * (2 * j + 1) + (t - W * 2 ^ k) := by
          have hsub : W * 2 ^ k + (t - W * 2 ^ k) = t := Nat.add_sub_of_le hge
          have hring : W * 2 ^ (k + 1) * j + W * 2 ^ k = W * 2 ^ k * (2 * j + 1) := by rw [pow_succ]; ring
          linarith
        have ht2 : t - W * 2 ^ k < W * 2 ^ k := by rw [hpow_w] at ht; omega
        rw [heq, word_testBit B hB_ltW hj21 ht2]
        rw [Nat.mul_comm (B (2 * j + 1)), testBit_add_two_pow_mul_of_ge (hB_ltW (2 * j) hj2) hge]
    · intro t ht
      apply high_bit B hB_ltW
      have : W * 2 ^ k * 2 ^ (D - k) = W * 2 ^ (k + 1) * 2 ^ (D - (k + 1)) := by
        rw [hpow_n, pow_succ]; ring
      omega
  have hm_word : m = word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun _ => 2 ^ (Wout * 2 ^ k) - 1) := by
    dsimp [m, compactMask]
    rw [hlen, ones_word (W * ((1 : ℕ) <<< (k + 1))) ((1 : ℕ) <<< (D - (k + 1))) (by simp [Nat.one_shiftLeft]; positivity)]
    simp only [Nat.one_shiftLeft]
    rw [word_mul_right]
    apply word_congr; intro _ _; simp
  have hpair_lt : ∀ j < 2 ^ (D - (k + 1)), B (2 * j) + B (2 * j + 1) * 2 ^ (W * 2 ^ k) < 2 ^ (W * 2 ^ (k + 1)) := by
    intro j hj
    have h0 := hB_ltW (2 * j) (by rw [hpow_n]; omega)
    have h1 := hB_ltW (2 * j + 1) (by rw [hpow_n]; omega)
    rw [hpow_w, pow_add]; nlinarith
  have hm_lt : ∀ j < 2 ^ (D - (k + 1)), 2 ^ (Wout * 2 ^ k) - 1 < 2 ^ (W * 2 ^ (k + 1)) := fun _ _ => by
    have h1 : 2 ^ (Wout * 2 ^ k) ≤ 2 ^ (W * 2 ^ (k + 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [hpow_w]; omega)
    have hpos : 0 < 2 ^ (Wout * 2 ^ k) := Nat.two_pow_pos _
    omega
  have hlo : lo = word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun j => B (2 * j)) := by
    dsimp [lo]; rw [hx_pair, hm_word, word_and (by positivity) _ _ hpair_lt hm_lt]
    apply word_congr; intro j hj
    have h0 := hB_lt (2 * j) (by rw [hpow_n]; omega)
    have hWsplit : W * 2 ^ k = Wout * 2 ^ k + (W - Wout) * 2 ^ k := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hW]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (B (2 * j + 1)), hWsplit,
      pow_add, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hhi : hi = word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun j => B (2 * j + 1)) := by
    dsimp [hi]; rw [Nat.one_shiftLeft, hx_pair, hm_word]
    have hsk : W * 2 ^ k + Wout * 2 ^ k ≤ W * 2 ^ (k + 1) := by rw [hpow_w]; omega
    rw [word_shr_and (by positivity) hsk _ hpair_lt]
    apply word_congr; intro j hj
    have h0 := hB_ltW (2 * j) (by rw [hpow_n]; omega)
    have h1 := hB_lt (2 * j + 1) (by rw [hpow_n]; omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (B (2 * j + 1)), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt h0, Nat.zero_add, Nat.mod_eq_of_lt h1]
  have h24_2_le : Wout * 2 ^ k + Wout * 2 ^ k ≤ W * 2 ^ (k + 1) := by rw [hpow_w]; omega
  have hhi_lt : ∀ j < 2 ^ (D - (k + 1)), B (2 * j + 1) * 2 ^ (Wout * 2 ^ k) < 2 ^ (W * 2 ^ (k + 1)) := by
    intro j hj
    have h1 := hB_lt (2 * j + 1) (by rw [hpow_n]; omega)
    have hmul : B (2 * j + 1) * 2 ^ (Wout * 2 ^ k) < 2 ^ (Wout * 2 ^ k + Wout * 2 ^ k) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) h24_2_le)
  have hhi_shl : hi <<< (Wout * ((1 : ℕ) <<< k)) =
      word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun j => B (2 * j + 1) * 2 ^ (Wout * 2 ^ k)) := by
    rw [hhi, Nat.one_shiftLeft]
    exact word_shl_lane (fun j => B (2 * j + 1)) hhi_lt
  rw [hlo, hhi_shl, word_or (by positivity)]
  · apply word_congr; intro j hj
    have h0 := hB_lt (2 * j) (by rw [hpow_n]; omega)
    have hor : B (2 * j) ||| B (2 * j + 1) * 2 ^ (Wout * 2 ^ k) =
        B (2 * j) + B (2 * j + 1) * 2 ^ (Wout * 2 ^ k) := by
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_or, Nat.mul_comm (B (2 * j + 1))]
      by_cases hu : u < Wout * 2 ^ k
      · rw [testBit_add_two_pow_mul_of_lt h0 hu, Nat.testBit_two_pow_mul]
        have hnot : ¬ (Wout * 2 ^ k ≤ u) := by omega
        simp [hnot]
      · have hge : Wout * 2 ^ k ≤ u := by omega
        rw [testBit_add_two_pow_mul_of_ge h0 hge, Nat.testBit_two_pow_mul,
          Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
        simp [hge]
    rw [hor]
    dsimp [B]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega, word_split, pow_mul]
    congr 1
    · apply word_congr; intro u _; congr 1; ring
    · rw [mul_comm]; congr 1
      apply word_congr; intro u _; congr 1; ring
  · intro j hj
    exact lt_of_lt_of_le (hB_lt (2 * j) (by rw [hpow_n]; omega))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [hpow_w]; omega))
  · exact hhi_lt

end M847f.BaseSieve

end



-- ==================== m847f_basesieve_chunks.lean ====================

noncomputable section

namespace M847f.SievePipeline
open M847f.Const

open Finset

-- Re-using exact locked constants

/-- Precomputed 96-bit SWAR constants built ONCE at startup and shared across all 2734 rows. -/
structure SieveCtx where
  rowPoly96 : ℕ
  cap96 : ℕ
  ones96 : ℕ
  guard96 : ℕ
  full96 : ℕ
  mask35 : ℕ
  mask56 : ℕ
  add63 : ℕ
  val48 : ℕ
  valB : ℕ
  p2 : ℕ
  p3 : ℕ
  p5 : ℕ
  p7 : ℕ
  p11 : ℕ
  p13 : ℕ
  p17 : ℕ
  p19 : ℕ
  p23 : ℕ
  p29 : ℕ
  p31 : ℕ
  p37 : ℕ
  p41 : ℕ
  p43 : ℕ
  p47 : ℕ
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  cm96 : List ℕ
  cm384 : List ℕ
  mMod4 : ℕ

/-- `exclude_wheel`: `n.Coprime wheel` iff not divisible by any prime `2..37`. -/
theorem exclude_wheel (n : ℕ) : n.Coprime wheel ↔
    n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 11 ≠ 0 ∧ n % 13 ≠ 0 ∧
    n % 17 ≠ 0 ∧ n % 19 ≠ 0 ∧ n % 23 ≠ 0 ∧ n % 29 ≠ 0 ∧ n % 31 ≠ 0 ∧ n % 37 ≠ 0 ∧
    n % 41 ≠ 0 ∧ n % 43 ≠ 0 ∧ n % 47 ≠ 0 := by
  have atp (p : ℕ) (hp : p.Prime) : n.Coprime p ↔ n % p ≠ 0 := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [show wheel = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * (31 * (37 * (41 * (43 * 47))))))))))))) by decide]
  simp only [Nat.coprime_mul_iff_right,
    atp 2 (by decide), atp 3 (by decide), atp 5 (by decide), atp 7 (by decide),
    atp 11 (by decide), atp 13 (by decide), atp 17 (by decide), atp 19 (by decide),
    atp 23 (by decide), atp 29 (by decide), atp 31 (by decide), atp 37 (by decide),
    atp 41 (by decide), atp 43 (by decide), atp 47 (by decide)]

/-- Interval count additivity for disjoint split `[lo, lo + w1) union [lo + w1, lo + w1 + w2)`. -/
theorem card_Ico_rough_add (lo w1 w2 : ℕ) :
    ((Finset.Ico lo (lo + (w1 + w2))).filter (fun n => n.Coprime wheel)).card =
    ((Finset.Ico lo (lo + w1)).filter (fun n => n.Coprime wheel)).card +
    ((Finset.Ico (lo + w1) (lo + w1 + w2)).filter (fun n => n.Coprime wheel)).card := by
  have hunion : Finset.Ico lo (lo + (w1 + w2)) =
      Finset.Ico lo (lo + w1) ∪ Finset.Ico (lo + w1) (lo + w1 + w2) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico lo (lo + w1)) (Finset.Ico (lo + w1) (lo + w1 + w2)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

theorem card_Ioc_eq_Ico_succ (prev edge : ℕ) :
    ((Finset.Ioc prev edge).filter (fun n => n.Coprime wheel)).card =
    ((Finset.Ico (prev + 1) (prev + 1 + (edge - prev))).filter (fun n => n.Coprime wheel)).card := by
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]; omega

theorem card_Ico_eq_range_filter (lo w : ℕ) (hw : w ≤ 56) :
    ((Finset.Ico lo (lo + w)).filter (fun n => n.Coprime wheel)).card =
    ((Finset.range 56).filter (fun j => decide (j < w) && decide ((lo + j).Coprime wheel))).card := by
  refine Finset.card_bij (fun n _ => n - lo) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hn ⊢
    exact ⟨by omega, by omega, by rw [show lo + (n - lo) = n by omega]; exact hn.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨lo + j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩, by omega⟩

end M847f.SievePipeline

end



-- ==================== m847f_profile_pq.lean ====================

noncomputable section

namespace M847f.Profile24
open M847f.Const

open Finset



private theorem pow_mod_sq (b : ℕ) (hb : 1 ≤ b) :
    ∀ i : ℕ, b ^ i ≡ 1 + i * (b - 1) [MOD (b - 1) ^ 2] := by
  intro i
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have hmul := ih.mul_right b
    have hstep : (1 + i * (b - 1)) * b ≡ 1 + (i + 1) * (b - 1) [MOD (b - 1) ^ 2] := by
      set d := b - 1
      have hsub : b = d + 1 := by omega
      have heq : (1 + i * d) * b = (1 + (i + 1) * d) + i * d ^ 2 := by
        rw [hsub]; ring
      rw [heq, Nat.ModEq, Nat.add_mul_mod_self_right]
    rw [pow_succ]
    exact hmul.trans hstep

theorem word_mod_sq (b n : ℕ) (hb : 1 ≤ b) (f : ℕ → ℕ) :
    word b n f ≡ (∑ i ∈ range n, f i) + (b - 1) * (∑ i ∈ range n, i * f i) [MOD (b - 1) ^ 2] := by
  induction n with
  | zero => simp [word, Nat.ModEq]
  | succ n ih =>
    have hterm : f n * b ^ n ≡ f n * (1 + n * (b - 1)) [MOD (b - 1) ^ 2] :=
      (pow_mod_sq b hb n).mul_left (f n)
    have hsum := ih.add hterm
    have heq : ((∑ i ∈ range n, f i) + (b - 1) * (∑ i ∈ range n, i * f i)) + f n * (1 + n * (b - 1)) =
        (∑ i ∈ range (n + 1), f i) + (b - 1) * (∑ i ∈ range (n + 1), i * f i) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [word, Finset.sum_range_succ]
    change word b n f + f n * b ^ n ≡ _ [MOD (b - 1) ^ 2]
    exact heq ▸ hsum

/-- Exact `(∑ f i, ∑ i * f i)` extraction from a 48-bit-stride word of length `m <= 4096`
with `f i < 2^24` via a single `% ((2^48 - 1)^2)`. -/
theorem exactPQ48 {m : ℕ} (hm : m ≤ 4096) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 24) :
    let B := 2 ^ 48 - 1
    let r := word (2 ^ 48) m f % (B * B)
    r % B = ∑ i ∈ range m, f i ∧ r / B = ∑ i ∈ range m, i * f i := by
  intro B r
  have hB : 0 < B := by decide
  have hP_lt : ∑ i ∈ range m, f i < B := by
    have h1 : ∑ i ∈ range m, f i ≤ ∑ _i ∈ range m, (2 ^ 24 - 1) :=
      Finset.sum_le_sum (fun i hi => by have := hf i (Finset.mem_range.mp hi); omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    dsimp [B]; omega
  have hQ_lt : ∑ i ∈ range m, i * f i < B := by
    have h1 : ∑ i ∈ range m, i * f i ≤ ∑ i ∈ range m, i * (2 ^ 24 - 1) :=
      Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left i (by have := hf i (Finset.mem_range.mp hi); omega))
    have h2 : ∑ i ∈ range m, i * (2 ^ 24 - 1) = (∑ i ∈ range m, i) * (2 ^ 24 - 1) := by
      rw [← Finset.sum_mul]
    have h3 : ∑ i ∈ range m, i ≤ 4096 * 4096 := by
      have hle : ∑ i ∈ range m, i ≤ ∑ _i ∈ range m, 4096 :=
        Finset.sum_le_sum (fun i hi => by have := Finset.mem_range.mp hi; omega)
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      exact hle.trans (Nat.mul_le_mul_right 4096 hm)
    have h4 : 4096 * 4096 * (2 ^ 24 - 1) < B := by decide
    have h5 : (∑ i ∈ range m, i) * (2 ^ 24 - 1) ≤ 4096 * 4096 * (2 ^ 24 - 1) :=
      Nat.mul_le_mul_right _ h3
    omega
  have hlt : (∑ i ∈ range m, f i) + B * (∑ i ∈ range m, i * f i) < B * B := by
    have hQ1 : ∑ i ∈ range m, i * f i + 1 ≤ B := by omega
    nlinarith
  have hmod := word_mod_sq (2 ^ 48) m (by decide) f
  rw [Nat.ModEq, sq] at hmod
  change r = ((∑ i ∈ range m, f i) + B * (∑ i ∈ range m, i * f i)) % (B * B) at hmod
  rw [Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_lt]
  · rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hP_lt, Nat.zero_add]

structure Profile (LP : ℕ) (f : ℕ → ℕ) where
  len : ℕ
  sums : ℕ → ℕ
  maxs : ℕ → ℕ
  zero_above : ∀ i, len * LP ≤ i → f i = 0
  sum_ok : ∀ p < len, ∑ r ∈ range LP, f (p * LP + r) ≤ sums p
  max_ok : ∀ p < len, ∀ r < LP, f (p * LP + r) ≤ maxs p

def profileBandBound (LP : ℕ) {f g : ℕ → ℕ} (pf : Profile LP f) (pg : Profile LP g) (t : ℕ) : ℕ :=
  (∑ p ∈ range (t + 1),
    if p < pf.len ∧ t - p < pg.len then
      min (pf.sums p * pg.maxs (t - p)) (pf.maxs p * pg.sums (t - p))
    else 0) +
  (if t = 0 then 0 else
    ∑ p ∈ range t,
      if p < pf.len ∧ t - 1 - p < pg.len then
        min (pf.sums p * pg.maxs (t - 1 - p)) (pf.maxs p * pg.sums (t - 1 - p))
      else 0)

private theorem block_pair_le {LP p q i : ℕ} (hLP : 0 < LP) {f g : ℕ → ℕ}
    (pf : Profile LP f) (pg : Profile LP g) (hp : p < pf.len) (hq : q < pg.len) :
    ∑ v ∈ (antidiagonal i).filter (fun v => v.1 / LP = p ∧ v.2 / LP = q), f v.1 * g v.2 ≤
      min (pf.sums p * pg.maxs q) (pf.maxs p * pg.sums q) := by
  let S := (antidiagonal i).filter (fun v => v.1 / LP = p ∧ v.2 / LP = q)
  apply le_min
  · calc
      ∑ v ∈ S, f v.1 * g v.2
          ≤ ∑ v ∈ S, f v.1 * pg.maxs q := by
            apply Finset.sum_le_sum
            intro v hv
            obtain ⟨_, _, hq2⟩ := Finset.mem_filter.mp hv
            have heq : v.2 = q * LP + v.2 % LP := by
              have := Nat.div_add_mod v.2 LP; rw [hq2] at this; linarith
            rw [heq]
            exact Nat.mul_le_mul_left _ (pg.max_ok q hq (v.2 % LP) (Nat.mod_lt _ hLP))
      _ = (∑ v ∈ S, f v.1) * pg.maxs q := by rw [← Finset.sum_mul]
      _ ≤ (∑ r ∈ range LP, f (p * LP + r)) * pg.maxs q := by
            apply Nat.mul_le_mul_right
            have hmaps : ∀ v ∈ S, v.1 % LP ∈ range LP := fun v _ =>
              Finset.mem_range.mpr (Nat.mod_lt _ hLP)
            have hinj : ∀ u ∈ S, ∀ v ∈ S, u.1 % LP = v.1 % LP → u = v := by
              intro u hu v hv hmod
              obtain ⟨hui, hu1, _⟩ := Finset.mem_filter.mp hu
              obtain ⟨hvi, hv1, _⟩ := Finset.mem_filter.mp hv
              have hu1eq : u.1 = v.1 := by
                have hdu := Nat.div_add_mod u.1 LP
                have hdv := Nat.div_add_mod v.1 LP
                rw [hu1] at hdu
                rw [hv1] at hdv
                omega
              have husum := Finset.HasAntidiagonal.mem_antidiagonal.mp hui
              have hvsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hvi
              exact Prod.ext hu1eq (by omega)
            have hsum_img : ∑ v ∈ S, f v.1 = ∑ r ∈ S.image (fun v => v.1 % LP), f (p * LP + r) := by
              rw [Finset.sum_image (fun u hu v hv h => hinj u hu v hv h)]
              apply Finset.sum_congr rfl
              intro v hv
              obtain ⟨_, hp1, _⟩ := Finset.mem_filter.mp hv
              have heq : v.1 = p * LP + v.1 % LP := by
                have := Nat.div_add_mod v.1 LP; rw [hp1] at this; linarith
              conv_lhs => rw [heq]
            rw [hsum_img]
            exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
      _ ≤ pf.sums p * pg.maxs q := Nat.mul_le_mul_right _ (pf.sum_ok p hp)
  · calc
      ∑ v ∈ S, f v.1 * g v.2
          ≤ ∑ v ∈ S, pf.maxs p * g v.2 := by
            apply Finset.sum_le_sum
            intro v hv
            obtain ⟨_, hp1, _⟩ := Finset.mem_filter.mp hv
            have heq : v.1 = p * LP + v.1 % LP := by
              have := Nat.div_add_mod v.1 LP; rw [hp1] at this; linarith
            rw [heq]
            exact Nat.mul_le_mul_right _ (pf.max_ok p hp (v.1 % LP) (Nat.mod_lt _ hLP))
      _ = pf.maxs p * (∑ v ∈ S, g v.2) := by rw [← Finset.mul_sum]
      _ ≤ pf.maxs p * (∑ r ∈ range LP, g (q * LP + r)) := by
            apply Nat.mul_le_mul_left
            have hmaps : ∀ v ∈ S, v.2 % LP ∈ range LP := fun v _ =>
              Finset.mem_range.mpr (Nat.mod_lt _ hLP)
            have hinj : ∀ u ∈ S, ∀ v ∈ S, u.2 % LP = v.2 % LP → u = v := by
              intro u hu v hv hmod
              obtain ⟨hui, _, hu2⟩ := Finset.mem_filter.mp hu
              obtain ⟨hvi, _, hv2⟩ := Finset.mem_filter.mp hv
              have hu2eq : u.2 = v.2 := by
                have hdu := Nat.div_add_mod u.2 LP
                have hdv := Nat.div_add_mod v.2 LP
                rw [hu2] at hdu
                rw [hv2] at hdv
                omega
              have husum := Finset.HasAntidiagonal.mem_antidiagonal.mp hui
              have hvsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hvi
              exact Prod.ext (by omega) hu2eq
            have hsum_img : ∑ v ∈ S, g v.2 = ∑ r ∈ S.image (fun v => v.2 % LP), g (q * LP + r) := by
              rw [Finset.sum_image (fun u hu v hv h => hinj u hu v hv h)]
              apply Finset.sum_congr rfl
              intro v hv
              obtain ⟨_, _, hq2⟩ := Finset.mem_filter.mp hv
              have heq : v.2 = q * LP + v.2 % LP := by
                have := Nat.div_add_mod v.2 LP; rw [hq2] at this; linarith
              conv_lhs => rw [heq]
            rw [hsum_img]
            exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
      _ ≤ pf.maxs p * pg.sums q := Nat.mul_le_mul_left _ (pg.sum_ok q hq)

theorem Profile.convolution_le {LP : ℕ} (hLP : 0 < LP) {f g : ℕ → ℕ}
    (pf : Profile LP f) (pg : Profile LP g) (i : ℕ) :
    conv f g i ≤ profileBandBound LP pf pg (i / LP) := by
  let t := i / LP
  let r := i % LP
  have hi : i = LP * t + r := (Nat.div_add_mod i LP).symm
  have hr : r < LP := Nat.mod_lt _ hLP
  let B0 := (antidiagonal t).filter (fun pq => pq.1 < pf.len ∧ pq.2 < pg.len)
  let B1 := if t = 0 then ∅ else (antidiagonal (t - 1)).filter (fun pq => pq.1 < pf.len ∧ pq.2 < pg.len)
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro pq h0 h1
    by_cases ht : t = 0
    · simp [B1, ht] at h1
    · simp only [B0, B1, ht, ↓reduceIte, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h0 h1
      omega
  unfold conv
  have hnz : (∑ v ∈ antidiagonal i, f v.1 * g v.2) =
      ∑ v ∈ (antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP), f v.1 * g v.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
    simp only [Finset.mem_filter] at hnot
    by_cases h1 : v.1 < pf.len * LP
    · have h2 : pg.len * LP ≤ v.2 := Nat.le_of_not_lt (fun h2 => hnot ⟨hv, h1, h2⟩)
      rw [pg.zero_above v.2 h2, mul_zero]
    · rw [pf.zero_above v.1 (Nat.le_of_not_lt h1), zero_mul]
  rw [hnz]
  have hmaps : ∀ v ∈ (antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP),
      (v.1 / LP, v.2 / LP) ∈ B0 ∪ B1 := by
    intro v hv
    obtain ⟨hvi, hv1, hv2⟩ := Finset.mem_filter.mp hv
    have hvsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hvi
    have hp : v.1 / LP < pf.len := (Nat.div_lt_iff_lt_mul hLP).mpr hv1
    have hq : v.2 / LP < pg.len := (Nat.div_lt_iff_lt_mul hLP).mpr hv2
    have hd1 := Nat.div_add_mod v.1 LP
    have hd2 := Nat.div_add_mod v.2 LP
    have hm1 : v.1 % LP < LP := Nat.mod_lt _ hLP
    have hm2 : v.2 % LP < LP := Nat.mod_lt _ hLP
    have hsum : LP * (v.1 / LP + v.2 / LP) + (v.1 % LP + v.2 % LP) = LP * t + r := by linarith
    have hmul_inj : ∀ {a b c d : ℕ}, b < LP → d < LP → LP * a + b = LP * c + d → a = c := by
      intro a b c d hb' hd' heq'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : LP * (a + 1) ≤ LP * c := Nat.mul_le_mul_left LP (by omega)
        rw [Nat.mul_succ] at this; omega
      · have : LP * (c + 1) ≤ LP * a := Nat.mul_le_mul_left LP (by omega)
        rw [Nat.mul_succ] at this; omega
    by_cases hc : LP ≤ v.1 % LP + v.2 % LP
    · have hsum1 : LP * (v.1 / LP + v.2 / LP + 1) + (v.1 % LP + v.2 % LP - LP) = LP * t + r := by
        rw [Nat.mul_succ]
        have hsub : LP + (v.1 % LP + v.2 % LP - LP) = v.1 % LP + v.2 % LP := by omega
        linarith
      have heq : v.1 / LP + v.2 / LP + 1 = t := hmul_inj (by omega) hr hsum1
      have htnz : t ≠ 0 := by rw [← heq]; exact Nat.succ_ne_zero _
      apply Finset.mem_union_right
      simp only [B1, htnz, ↓reduceIte, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by rw [← heq]; exact (Nat.add_sub_cancel _ 1).symm, hp, hq⟩
    · have heq : v.1 / LP + v.2 / LP = t := hmul_inj (by omega) hr hsum
      apply Finset.mem_union_left
      simp only [B0, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨heq, hp, hq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_union hdisj]
  have hfib_sub (pq : ℕ × ℕ) (hp : pq.1 < pf.len) (hq : pq.2 < pg.len) :
      ((antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP)).filter
        (fun v => (v.1 / LP, v.2 / LP) = pq) =
      (antidiagonal i).filter (fun v => v.1 / LP = pq.1 ∧ v.2 / LP = pq.2) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _, _⟩, hdiv⟩
      exact ⟨h1, congrArg Prod.fst hdiv, congrArg Prod.snd hdiv⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, ?_⟩, Prod.ext h2 h3⟩
      · exact (Nat.div_lt_iff_lt_mul hLP).mp (h2.symm ▸ hp)
      · exact (Nat.div_lt_iff_lt_mul hLP).mp (h3.symm ▸ hq)
  have hB0 : (∑ pq ∈ B0, ∑ v ∈ ((antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP)).filter
      (fun v => (v.1 / LP, v.2 / LP) = pq), f v.1 * g v.2) ≤
      ∑ p ∈ range (t + 1), if p < pf.len ∧ t - p < pg.len then
        min (pf.sums p * pg.maxs (t - p)) (pf.maxs p * pg.sums (t - p)) else 0 := by
    have h1 : (∑ pq ∈ B0, ∑ v ∈ ((antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP)).filter
        (fun v => (v.1 / LP, v.2 / LP) = pq), f v.1 * g v.2) ≤
        ∑ pq ∈ B0, min (pf.sums pq.1 * pg.maxs pq.2) (pf.maxs pq.1 * pg.sums pq.2) := by
      apply Finset.sum_le_sum
      intro pq hpq
      obtain ⟨_, hp, hq⟩ := Finset.mem_filter.mp hpq
      rw [hfib_sub pq hp hq]
      exact block_pair_le hLP pf pg hp hq
    refine h1.trans (le_of_eq ?_)
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => (p, t - p)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      simp only [B0, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, hp.2.1, hp.2.2⟩
    · intro a _ b _ h; exact congrArg Prod.fst h
    · intro pq hpq
      simp only [B0, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      refine ⟨pq.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpq.2.1, by omega⟩,
        Prod.ext rfl (by omega)⟩
    · intro p _; rfl
  have hB1 : (∑ pq ∈ B1, ∑ v ∈ ((antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP)).filter
      (fun v => (v.1 / LP, v.2 / LP) = pq), f v.1 * g v.2) ≤
      if t = 0 then 0 else
        ∑ p ∈ range t, if p < pf.len ∧ t - 1 - p < pg.len then
          min (pf.sums p * pg.maxs (t - 1 - p)) (pf.maxs p * pg.sums (t - 1 - p)) else 0 := by
    by_cases ht : t = 0
    · simp [B1, ht]
    · simp only [ht, ↓reduceIte]
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
      have hB1eq : B1 = (antidiagonal (t - 1)).filter (fun pq => pq.1 < pf.len ∧ pq.2 < pg.len) := by
        simp [B1, ht]
      rw [hB1eq]
      have h1 : (∑ pq ∈ (antidiagonal (t - 1)).filter (fun pq => pq.1 < pf.len ∧ pq.2 < pg.len),
          ∑ v ∈ ((antidiagonal i).filter (fun v => v.1 < pf.len * LP ∧ v.2 < pg.len * LP)).filter
            (fun v => (v.1 / LP, v.2 / LP) = pq), f v.1 * g v.2) ≤
          ∑ pq ∈ (antidiagonal (t - 1)).filter (fun pq => pq.1 < pf.len ∧ pq.2 < pg.len),
            min (pf.sums pq.1 * pg.maxs pq.2) (pf.maxs pq.1 * pg.sums pq.2) := by
        apply Finset.sum_le_sum
        intro pq hpq
        obtain ⟨_, hp, hq⟩ := Finset.mem_filter.mp hpq
        rw [hfib_sub pq hp hq]
        exact block_pair_le hLP pf pg hp hq
      refine h1.trans (le_of_eq ?_)
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => (p, t - 1 - p)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, hp.2.1, hp.2.2⟩
      · intro a _ b _ h; exact congrArg Prod.fst h
      · intro pq hpq
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq
        have hsum_pq : pq.1 + pq.2 = t - 1 := hpq.1
        have hpq1_lt : pq.1 < t := by omega
        have hpq2_eq : t - 1 - pq.1 = pq.2 := by omega
        refine ⟨pq.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpq1_lt, hpq.2.1, by rw [hpq2_eq]; exact hpq.2.2⟩,
          Prod.ext rfl hpq2_eq⟩
      · intro p _; rfl
  unfold profileBandBound
  exact Nat.add_le_add hB0 hB1

end M847f.Profile24

end

-- ==================== m7e_pq_profile.lean ====================

/-!
Self-contained Stage 2 & Stage 3 profiling, exact `(P, Q)` extraction, and monotonic Mobius state
(`M847f.PQProfile`).
-/

noncomputable section

namespace M847f.PQProfile
open M847f.Const

open Finset


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

theorem word_mod_split {w l h : ℕ} (f : ℕ → ℕ) (hf : ∀ i < l + h, f i < 2 ^ w) :
    word (2 ^ w) (l + h) f % ((1 : ℕ) <<< (w * l)) = word (2 ^ w) l f ∧
    word (2 ^ w) (l + h) f >>> (w * l) = word (2 ^ w) h (fun j => f (l + j)) := by
  rw [word_split, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, ← pow_mul]
  have hlo : word (2 ^ w) l f < 2 ^ (w * l) := by
    rw [pow_mul]; exact word_bound _ _ _ (fun i hi => hf i (by omega))
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem word_sub_shr {w l h : ℕ} (f : ℕ → ℕ) (hf : ∀ i < l + h, f i < 2 ^ w) :
    word (2 ^ w) (l + h) f - ((word (2 ^ w) (l + h) f >>> (w * l)) <<< (w * l)) =
      word (2 ^ w) l f := by
  have hsp := word_mod_split (w := w) (l := l) (h := h) f hf
  rw [← hsp.1, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hd := Nat.div_add_mod (word (2 ^ w) (l + h) f) (2 ^ (w * l))
  rw [Nat.mul_comm] at hd; omega

private theorem word_testBit {w n i j : ℕ} (f : ℕ → ℕ) (hf : ∀ r < n, f r < 2 ^ w)
    (hi : i < n) (hj : j < w) :
    (word (2 ^ w) n f).testBit (w * i + j) = (f i).testBit j := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound (2 ^ w) i f (fun r hr => hf r (by omega))
  have v := hf i hi
  have bp : 0 < (2 ^ w) ^ i := Nat.pow_pos (Nat.two_pow_pos w)
  have hdig : (word (2 ^ w) n f / (2 ^ w) ^ i) % 2 ^ w = f i := by
    rw [eq, word_split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, word_split]
    simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one,
      pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]
  have h := congrArg (fun z : ℕ => z.testBit j) hdig
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow] at h
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true, Bool.true_and] using h

private theorem high_bit {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : w * n ≤ t) :
    (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

private theorem word_eq_of_testBit {w n x : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hlo : ∀ i < n, ∀ j < w, x.testBit (w * i + j) = (f i).testBit j)
    (hhi : ∀ t, w * n ≤ t → x.testBit t = false) :
    x = word (2 ^ w) n f := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w * n
  · let i := t / w
    let j := t % w
    have hi : i < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
    have hj : j < w := Nat.mod_lt _ hw
    have eq : w * i + j = t := Nat.div_add_mod t w
    rw [← eq, hlo i hi j hj, word_testBit f hf hi hj]
  · rw [hhi t (by omega), high_bit f hf (by omega)]

/-- Splits `word (2^24) (2 * m) f` into even and odd 48-bit-stride words. -/
theorem word24_even_odd {m : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 2 * m, f i < 2 ^ 24) :
    let w := word (2 ^ 24) (2 * m) f
    let mask := word (2 ^ 48) m (fun _ => 2 ^ 24 - 1)
    w &&& mask = word (2 ^ 48) m (fun j => f (2 * j)) ∧
    (w >>> 24) &&& mask = word (2 ^ 48) m (fun j => f (2 * j + 1)) := by
  intro w mask
  have hmask_lt : ∀ j < m, (2 ^ 24 - 1 : ℕ) < 2 ^ 48 := fun _ _ => by decide
  have hf_even : ∀ j < m, f (2 * j) < 2 ^ 48 := fun j hj => lt_trans (hf (2 * j) (by omega)) (by decide)
  have hf_odd : ∀ j < m, f (2 * j + 1) < 2 ^ 48 := fun j hj => lt_trans (hf (2 * j + 1) (by omega)) (by decide)
  constructor
  · apply word_eq_of_testBit (w := 48) (by decide) _ hf_even
    · intro j hj t ht
      rw [Nat.testBit_and, word_testBit _ hmask_lt hj ht, Nat.testBit_two_pow_sub_one]
      by_cases ht24 : t < 24
      · have heq : 48 * j + t = 24 * (2 * j) + t := by omega
        rw [heq, word_testBit f hf (by omega) ht24]; simp [ht24]
      · simp only [ht24, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hf (2 * j) (by omega)).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))).symm
    · intro t ht
      rw [Nat.testBit_and, high_bit _ hmask_lt ht, Bool.and_false]
  · apply word_eq_of_testBit (w := 48) (by decide) _ hf_odd
    · intro j hj t ht
      rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hmask_lt hj ht, Nat.testBit_two_pow_sub_one]
      by_cases ht24 : t < 24
      · have heq : 24 + (48 * j + t) = 24 * (2 * j + 1) + t := by omega
        rw [heq, word_testBit f hf (by omega) ht24]; simp [ht24]
      · simp only [ht24, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hf (2 * j + 1) (by omega)).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))).symm
    · intro t ht
      rw [Nat.testBit_and, high_bit _ hmask_lt ht, Bool.and_false]

/-- Padding a 24-bit word of length `N` to `2 * m` (`N ≤ 2 * m`) with zeros leaves the integer unchanged. -/
theorem word_pad_zero {b N M0 : ℕ} (hNM : N ≤ M0) (f : ℕ → ℕ) :
    word b N f = word b M0 (fun i => if i < N then f i else 0) := by
  have heq : M0 = N + (M0 - N) := by omega
  rw [heq, word_split]
  have h1 : word b N f = word b N (fun i => if i < N then f i else 0) :=
    word_congr (fun i hi => by simp [hi])
  have h2 : word b (M0 - N) (fun j => if N + j < N then f (N + j) else 0) = 0 := by
    unfold word; apply Finset.sum_eq_zero; intro j _; simp
  rw [h1, h2, Nat.mul_zero, Nat.add_zero]

private theorem pow_mod_sub_one (b : ℕ) (hb : 1 ≤ b) : ∀ i : ℕ, b ^ i ≡ 1 [MOD b - 1] := by
  intro i
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have h1 : b ≡ 1 [MOD b - 1] := by
      have hb_eq : b = 1 + (b - 1) * 1 := by omega
      rw [Nat.ModEq]
      conv_lhs => arg 1; rw [hb_eq]
      rw [Nat.add_mul_mod_self_left]
    simpa [pow_succ] using ih.mul h1

theorem word_mod_sub_one (b n : ℕ) (hb : 1 ≤ b) (f : ℕ → ℕ) :
    word b n f ≡ ∑ i ∈ range n, f i [MOD b - 1] := by
  induction n with
  | zero => simp [word, Nat.ModEq]
  | succ n ih =>
    have ht : f n * b ^ n ≡ f n * 1 [MOD b - 1] := (pow_mod_sub_one b hb n).mul_left (f n)
    rw [word, Finset.sum_range_succ, Finset.sum_range_succ]
    change word b n f + f n * b ^ n ≡ _ [MOD b - 1]
    simpa [Nat.mul_one] using ih.add ht

theorem sum_from_mod48 {m : ℕ} (hm : m ≤ 65536) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 24) :
    word (2 ^ 48) m f % (2 ^ 48 - 1) = ∑ i ∈ range m, f i := by
  have hlt : ∑ i ∈ range m, f i < 2 ^ 48 - 1 := by
    have h1 : ∑ i ∈ range m, f i ≤ ∑ _i ∈ range m, (2 ^ 24 - 1) :=
      Finset.sum_le_sum (fun i hi => by have := hf i (Finset.mem_range.mp hi); omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    omega
  have hmod := word_mod_sub_one (2 ^ 48) m (by decide) f
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod
  exact hmod

/-- Even+odd sum identity on `range (2 * m)`. -/
theorem sum_range_two_mul (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (2 * m), f i) = (∑ j ∈ range m, f (2 * j)) + (∑ j ∈ range m, f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Even+odd weighted sum identity on `range (2 * m)`. -/
theorem weighted_sum_range_two_mul (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (2 * m), i * f i) =
      2 * ((∑ j ∈ range m, j * f (2 * j)) + (∑ j ∈ range m, j * f (2 * j + 1))) +
      (∑ j ∈ range m, f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Fast exact `(P, Q)` extraction for `word (2^24) N f` via binary tree down to `≤ 8192` bins. -/
def pqLeaf24 (b48 b48sq mask24_48_4096 w : ℕ) : ℕ × ℕ :=
  let e := w &&& mask24_48_4096
  let o := (w >>> 24) &&& mask24_48_4096
  let re := e % b48sq
  let ro := o % b48sq
  let pe := re % b48
  let qe := re / b48
  let po := ro % b48
  let qo := ro / b48
  (pe + po, 2 * (qe + qo) + po)

def pqTree24Fuel (b48 b48sq mask24_48_4096 : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | _, 0, _ => (0, 0)
  | 0, _, w => pqLeaf24 b48 b48sq mask24_48_4096 w
  | fuel + 1, n, w =>
      if n ≤ 8192 then
        pqLeaf24 b48 b48sq mask24_48_4096 w
      else
        let half := n / 2
        let shift := 24 * half
        let hi := w >>> shift
        let lo := w - (hi <<< shift)
        let (p1, q1) := pqTree24Fuel b48 b48sq mask24_48_4096 fuel half lo
        let (p2, q2) := pqTree24Fuel b48 b48sq mask24_48_4096 fuel (n - half) hi
        (p1 + p2, q1 + q2 + half * p2)

def pqTree24 (b48 b48sq mask24_48_4096 n w : ℕ) : ℕ × ℕ :=
  pqTree24Fuel b48 b48sq mask24_48_4096 16 n w

theorem pqLeaf24_spec
    (hexact : ∀ {m : ℕ}, m ≤ 4096 → ∀ (g : ℕ → ℕ), (∀ i < m, g i < 2 ^ 24) →
      let B := 2 ^ 48 - 1
      let r := word (2 ^ 48) m g % (B * B)
      r % B = ∑ i ∈ range m, g i ∧ r / B = ∑ i ∈ range m, i * g i)
    {n : ℕ} (hn : n ≤ 8192) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ 24) :
    let b48 := 2 ^ 48 - 1
    let mask := word (2 ^ 48) 4096 (fun _ => 2 ^ 24 - 1)
    pqLeaf24 b48 (b48 * b48) mask (word (2 ^ 24) n f) =
      (∑ i ∈ range n, f i, ∑ i ∈ range n, i * f i) := by
  intro b48 mask
  let g : ℕ → ℕ := fun i => if i < n then f i else 0
  have hg : ∀ i < 2 * 4096, g i < 2 ^ 24 := fun i _ => by
    dsimp [g]; split_ifs with h
    · exact hf i h
    · decide
  have hw : word (2 ^ 24) n f = word (2 ^ 24) (2 * 4096) g := word_pad_zero (by omega) f
  have heo := word24_even_odd (m := 4096) g hg
  dsimp only at heo
  have he := hexact (m := 4096) le_rfl (fun j => g (2 * j)) (fun j hj => hg (2 * j) (by omega))
  have ho := hexact (m := 4096) le_rfl (fun j => g (2 * j + 1)) (fun j hj => hg (2 * j + 1) (by omega))
  dsimp only at he ho
  unfold pqLeaf24
  dsimp only
  rw [hw, heo.1, heo.2]
  change (word (2 ^ 48) 4096 (fun j => g (2 * j)) % (b48 * b48) % b48 +
      word (2 ^ 48) 4096 (fun j => g (2 * j + 1)) % (b48 * b48) % b48,
      2 * (word (2 ^ 48) 4096 (fun j => g (2 * j)) % (b48 * b48) / b48 +
      word (2 ^ 48) 4096 (fun j => g (2 * j + 1)) % (b48 * b48) / b48) +
      word (2 ^ 48) 4096 (fun j => g (2 * j + 1)) % (b48 * b48) % b48) = _
  rw [he.1, he.2, ho.1, ho.2, ← sum_range_two_mul, ← weighted_sum_range_two_mul]
  have hP : ∑ i ∈ range (2 * 4096), g i = ∑ i ∈ range n, f i := by
    have hsplit : 2 * 4096 = n + (2 * 4096 - n) := by omega
    rw [hsplit, Finset.sum_range_add]
    have h1 : ∑ i ∈ range n, g i = ∑ i ∈ range n, f i :=
      Finset.sum_congr rfl (fun i hi => by simp [g, Finset.mem_range.mp hi])
    have h2 : ∑ i ∈ range (2 * 4096 - n), g (n + i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [g])
    rw [h1, h2, Nat.add_zero]
  have hQ : ∑ i ∈ range (2 * 4096), i * g i = ∑ i ∈ range n, i * f i := by
    have hsplit : 2 * 4096 = n + (2 * 4096 - n) := by omega
    rw [hsplit, Finset.sum_range_add]
    have h1 : ∑ i ∈ range n, i * g i = ∑ i ∈ range n, i * f i :=
      Finset.sum_congr rfl (fun i hi => by simp [g, Finset.mem_range.mp hi])
    have h2 : ∑ i ∈ range (2 * 4096 - n), (n + i) * g (n + i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [g])
    rw [h1, h2, Nat.add_zero]
  rw [hP, hQ]

theorem pqTree24Fuel_spec
    (hexact : ∀ {m : ℕ}, m ≤ 4096 → ∀ (g : ℕ → ℕ), (∀ i < m, g i < 2 ^ 24) →
      let B := 2 ^ 48 - 1
      let r := word (2 ^ 48) m g % (B * B)
      r % B = ∑ i ∈ range m, g i ∧ r / B = ∑ i ∈ range m, i * g i) :
    ∀ (fuel n : ℕ) (f : ℕ → ℕ), n ≤ 8192 * 2 ^ fuel → (∀ i < n, f i < 2 ^ 24) →
      let b48 := 2 ^ 48 - 1
      let mask := word (2 ^ 48) 4096 (fun _ => 2 ^ 24 - 1)
      pqTree24Fuel b48 (b48 * b48) mask fuel n (word (2 ^ 24) n f) =
        (∑ i ∈ range n, f i, ∑ i ∈ range n, i * f i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n f hle hf b48 mask
    cases n with
    | zero => simp [pqTree24Fuel]
    | succ m =>
      simp only [pqTree24Fuel]
      exact pqLeaf24_spec hexact (by simpa using hle) f hf
  | succ fuel ih =>
    intro n f hle hf b48 mask
    cases n with
    | zero => simp [pqTree24Fuel]
    | succ m =>
      simp only [pqTree24Fuel]
      by_cases hsmall : m + 1 ≤ 8192
      · rw [ite_eq_left hsmall]
        exact pqLeaf24_spec hexact hsmall f hf
      · rw [ite_eq_right hsmall]
        let half := (m + 1) / 2
        have hpow : 8192 * 2 ^ (fuel + 1) = 2 * (8192 * 2 ^ fuel) := by rw [pow_succ]; ring
        have hh1 : half ≤ 8192 * 2 ^ fuel := by dsimp [half]; omega
        have hh2 : m + 1 - half ≤ 8192 * 2 ^ fuel := by dsimp [half]; omega
        have hlen : m + 1 = half + (m + 1 - half) := by dsimp [half]; omega
        have hsp := word_mod_split (w := 24) (l := half) (h := m + 1 - half) f (by intro i hi; apply hf; omega)
        have hlo := word_sub_shr (w := 24) (l := half) (h := m + 1 - half) f (by intro i hi; apply hf; omega)
        rw [← hlen] at hsp hlo
        rw [hlo, hsp.2]
        rw [ih half f hh1 (fun i hi => hf i (by omega)),
          ih (m + 1 - half) (fun j => f (half + j)) hh2 (fun j hj => hf (half + j) (by omega))]
        ext
        · dsimp only
          conv_rhs => rw [hlen, Finset.sum_range_add]
        · dsimp only
          conv_rhs => rw [hlen, Finset.sum_range_add]
          have hr : ∑ j ∈ range (m + 1 - half), (half + j) * f (half + j) =
              (∑ j ∈ range (m + 1 - half), j * f (half + j)) + half * (∑ j ∈ range (m + 1 - half), f (half + j)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
          rw [hr]; ring

theorem pqTree24_spec
    (hexact : ∀ {m : ℕ}, m ≤ 4096 → ∀ (g : ℕ → ℕ), (∀ i < m, g i < 2 ^ 24) →
      let B := 2 ^ 48 - 1
      let r := word (2 ^ 48) m g % (B * B)
      r % B = ∑ i ∈ range m, g i ∧ r / B = ∑ i ∈ range m, i * g i)
    {n : ℕ} (hn : n ≤ 536870912) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ 24) :
    let b48 := 2 ^ 48 - 1
    let mask := word (2 ^ 48) 4096 (fun _ => 2 ^ 24 - 1)
    pqTree24 b48 (b48 * b48) mask n (word (2 ^ 24) n f) =
      (∑ i ∈ range n, f i, ∑ i ∈ range n, i * f i) :=
  pqTree24Fuel_spec hexact 16 n f (by omega) hf

end M847f.PQProfile

end

-- ==================== m7e_mob_profile.lean ====================


-- ==================== m847f_mob_profile.lean ====================

noncomputable section

namespace M847f.MobProfile
open M847f.Const Finset

theorem nat_div_le_real {a b : ℕ} : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := Nat.cast_div_le

theorem le_cdiv_real {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  unfold cdiv
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv; omega
  exact_mod_cast h

/-- Monotonic scalar Mobius state for `D <= Dmax` carrying both `L_lo` and `L_hi`. -/
structure MobState where
  D : ℕ
  H_lo : ℕ
  H_hi : ℕ
  M_int : ℤ
  L_lo : ℤ
  L_hi : ℤ
  A_int : ℕ
  AL_lo : ℕ

def H_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (roughMu d : ℝ) / (d : ℝ)
def M_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (roughMu d : ℝ)
def L_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (roughMu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))
def A_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, |(roughMu d : ℝ)|
def AL_real (roughMu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, |(roughMu d : ℝ)| * Real.log (d : ℝ)

def MobState.Valid (roughMu : ℕ → ℤ) (st : MobState) : Prop :=
  st.D ≤ Dmax ∧
  (st.H_lo : ℝ) / (Q56 : ℝ) ≤ H_real roughMu st.D ∧
  H_real roughMu st.D ≤ (st.H_hi : ℝ) / (Q56 : ℝ) ∧
  M_real roughMu st.D = (st.M_int : ℝ) ∧
  (st.L_lo : ℝ) / (Q56 : ℝ) ≤ L_real roughMu st.D ∧
  L_real roughMu st.D ≤ (st.L_hi : ℝ) / (Q56 : ℝ) ∧
  A_real roughMu st.D = (st.A_int : ℝ) ∧
  (st.AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_real roughMu st.D

def MobState.init : MobState := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem MobState.init_valid (roughMu : ℕ → ℤ) : MobState.init.Valid roughMu := by
  simp [MobState.Valid, MobState.init, H_real, M_real, L_real, A_real, AL_real]

def stepMob (roughMu : ℕ → ℤ) (logNatBounds56 : ℕ → ℕ × ℕ) (logBLo56 logBHi56 : ℕ)
    (st : MobState) : Bool × MobState :=
  let d := st.D + 1
  if Dmax < d then (false, st)
  else
    let mu := roughMu d
    if mu = 0 then (true, { st with D := d })
    else
      let invLo := Q56 / d
      let invHi := cdiv Q56 d
      let (llo, lhi) := logNatBounds56 d
      if mu = 1 then
        (true, ⟨d, st.H_lo + invLo, st.H_hi + invHi, st.M_int + 1,
          st.L_lo + ((logBLo56 + llo : ℕ) : ℤ),
          st.L_hi + ((logBHi56 + lhi : ℕ) : ℤ),
          st.A_int + 1, st.AL_lo + llo⟩)
      else if mu = -1 then
        if invHi ≤ st.H_lo ∧ invLo ≤ st.H_hi then
          (true, ⟨d, st.H_lo - invHi, st.H_hi - invLo, st.M_int - 1,
            st.L_lo - ((logBHi56 + lhi : ℕ) : ℤ),
            st.L_hi - ((logBLo56 + llo : ℕ) : ℤ),
            st.A_int + 1, st.AL_lo + llo⟩)
        else (false, st)
      else (false, st)

theorem stepMob_sound
    {roughMu : ℕ → ℤ} {logNatBounds56 : ℕ → ℕ × ℕ} {logBLo56 logBHi56 : ℕ}
    (hlogB_lo : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hlog_spec : ∀ n, 1 ≤ n →
      ((logNatBounds56 n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
      (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logNatBounds56 n).2 : ℝ))
    {st st' : MobState} (hv : st.Valid roughMu)
    (hok : stepMob roughMu logNatBounds56 logBLo56 logBHi56 st = (true, st')) :
    st'.Valid roughMu ∧ st'.D = st.D + 1 := by
  unfold stepMob at hok
  dsimp only at hok
  set d := st.D + 1 with hd_def
  have hd_pos : 0 < d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hIcc : Icc 1 d = insert d (Icc 1 st.D) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnotmem : d ∉ Icc 1 st.D := by simp [hd_def]
  have hH_step : H_real roughMu d = H_real roughMu st.D + (roughMu d : ℝ) / (d : ℝ) := by
    unfold H_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hM_step : M_real roughMu d = M_real roughMu st.D + (roughMu d : ℝ) := by
    unfold M_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hL_step : L_real roughMu d = L_real roughMu st.D + (roughMu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
    unfold L_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hA_step : A_real roughMu d = A_real roughMu st.D + |(roughMu d : ℝ)| := by
    unfold A_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hAL_step : AL_real roughMu d = AL_real roughMu st.D + |(roughMu d : ℝ)| * Real.log (d : ℝ) := by
    unfold AL_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  by_cases hdD : Dmax < d
  · simp [hdD] at hok
  · simp only [hdD, ↓reduceIte] at hok
    have hd_le : d ≤ Dmax := by omega
    by_cases hmu0 : roughMu d = 0
    · simp only [hmu0, ↓reduceIte, Prod.mk.injEq, true_and] at hok
      subst hok
      obtain ⟨_, hHlo, hHhi, hM, hLlo, hLhi, hA, hAL⟩ := hv
      refine ⟨⟨hd_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [hH_step, hmu0]; simpa using hHlo
      · rw [hH_step, hmu0]; simpa using hHhi
      · rw [hM_step, hmu0]; simpa using hM
      · rw [hL_step, hmu0]; simpa using hLlo
      · rw [hL_step, hmu0]; simpa using hLhi
      · rw [hA_step, hmu0]; simpa using hA
      · rw [hAL_step, hmu0]; simpa using hAL
    · simp only [hmu0, ↓reduceIte] at hok
      have hinvLo : ((Q56 / d : ℕ) : ℝ) / (Q56 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by
        have h1 : ((Q56 / d : ℕ) : ℝ) ≤ (Q56 : ℝ) / (d : ℝ) := Nat.cast_div_le
        have h2 := div_le_div_of_nonneg_right h1 hQ56.le
        have h3 : (Q56 : ℝ) / (d : ℝ) / (Q56 : ℝ) = (1 : ℝ) / (d : ℝ) := by field_simp [hQ56.ne', hdR_pos.ne']
        linarith
      have hinvHi : (1 : ℝ) / (d : ℝ) ≤ (cdiv Q56 d : ℝ) / (Q56 : ℝ) := by
        have h1 : (Q56 : ℝ) / (d : ℝ) ≤ (cdiv Q56 d : ℝ) := le_cdiv_real hd_pos
        have h2 := div_le_div_of_nonneg_right h1 hQ56.le
        have h3 : (Q56 : ℝ) / (d : ℝ) / (Q56 : ℝ) = (1 : ℝ) / (d : ℝ) := by field_simp [hQ56.ne', hdR_pos.ne']
        linarith
      have hlogd := hlog_spec d hd_ge1
      have hllo_le : ((logNatBounds56 d).1 : ℝ) / (Q56 : ℝ) ≤ Real.log (d : ℝ) := by
        rw [div_le_iff₀ hQ56]; linarith [hlogd.1]
      have hlhi_ge : Real.log (d : ℝ) ≤ ((logNatBounds56 d).2 : ℝ) / (Q56 : ℝ) := by
        rw [le_div_iff₀ hQ56]; linarith [hlogd.2]
      have hlB_lo : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
        rw [div_le_iff₀ hQ56]; linarith
      have hlB_hi : Real.log (B : ℝ) ≤ (logBHi56 : ℝ) / (Q56 : ℝ) := by
        rw [le_div_iff₀ hQ56]; linarith
      obtain ⟨_, hHlo, hHhi, hM, hLlo, hLhi, hA, hAL⟩ := hv
      by_cases hmu1 : roughMu d = 1
      · simp only [hmu1, ↓reduceIte, Prod.mk.injEq, true_and] at hok
        subst hok
        refine ⟨⟨hd_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hH_step, hmu1]; push_cast; rw [add_div]; linarith
        · rw [hH_step, hmu1]; push_cast; rw [add_div]; linarith
        · rw [hM_step, hmu1, hM]; push_cast; ring
        · rw [hL_step, hmu1]; push_cast; rw [add_div, add_div]; linarith
        · rw [hL_step, hmu1]; push_cast; rw [add_div, add_div]; linarith
        · rw [hA_step, hmu1, hA]; norm_num
        · rw [hAL_step, hmu1]; push_cast; rw [add_div]; norm_num; linarith
      · simp only [hmu1, ↓reduceIte] at hok
        by_cases hmum : roughMu d = -1
        · simp only [hmum, ↓reduceIte] at hok
          by_cases hsub : cdiv Q56 d ≤ st.H_lo ∧ Q56 / d ≤ st.H_hi
          · simp only [hsub, and_self, ↓reduceIte, Prod.mk.injEq, true_and] at hok
            subst hok
            refine ⟨⟨hd_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
            · rw [hH_step, hmum]; dsimp only
              rw [Nat.cast_sub hsub.1, sub_div]
              have hneg : ((-1 : ℤ) : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) := by push_cast; ring
              rw [hneg]; linarith
            · rw [hH_step, hmum]; dsimp only
              rw [Nat.cast_sub hsub.2, sub_div]
              have hneg : ((-1 : ℤ) : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) := by push_cast; ring
              rw [hneg]; linarith
            · rw [hM_step, hmum, hM]; push_cast; ring
            · rw [hL_step, hmum]; dsimp only; push_cast
              rw [sub_div, add_div]; linarith
            · rw [hL_step, hmum]; dsimp only; push_cast
              rw [sub_div, add_div]; linarith
            · rw [hA_step, hmum, hA]; norm_num
            · rw [hAL_step, hmum]; dsimp only; push_cast
              rw [add_div]; norm_num; linarith
          · simp [hsub] at hok
        · simp [hmum] at hok

def advanceMobLoop (roughMu : ℕ → ℤ) (logNatBounds56 : ℕ → ℕ × ℕ) (logBLo56 logBHi56 : ℕ) :
    ℕ → MobState → Bool × MobState
  | 0, st => (true, st)
  | k + 1, st =>
      let (ok, st1) := stepMob roughMu logNatBounds56 logBLo56 logBHi56 st
      if ok then advanceMobLoop roughMu logNatBounds56 logBLo56 logBHi56 k st1
      else (false, st1)

def advanceMob (roughMu : ℕ → ℤ) (logNatBounds56 : ℕ → ℕ × ℕ) (logBLo56 logBHi56 targetD : ℕ)
    (st : MobState) : Bool × MobState :=
  if st.D ≤ targetD then
    advanceMobLoop roughMu logNatBounds56 logBLo56 logBHi56 (targetD - st.D) st
  else (false, st)

theorem advanceMobLoop_sound
    {roughMu : ℕ → ℤ} {logNatBounds56 : ℕ → ℕ × ℕ} {logBLo56 logBHi56 : ℕ}
    (hlogB_lo : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hlog_spec : ∀ n, 1 ≤ n →
      ((logNatBounds56 n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
      (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logNatBounds56 n).2 : ℝ)) :
    ∀ k (st st' : MobState),
      st.Valid roughMu →
      advanceMobLoop roughMu logNatBounds56 logBLo56 logBHi56 k st = (true, st') →
      st'.Valid roughMu ∧ st'.D = st.D + k := by
  intro k
  induction k with
  | zero =>
    intro st st' hv hok
    simp only [advanceMobLoop, Prod.mk.injEq, true_and] at hok
    subst hok; exact ⟨hv, by omega⟩
  | succ k ih =>
    intro st st' hv hok
    unfold advanceMobLoop at hok
    cases hst : stepMob roughMu logNatBounds56 logBLo56 logBHi56 st with
    | mk ok1 st1 =>
      rw [hst] at hok
      dsimp only at hok
      cases ok1 with
      | false => simp at hok
      | true =>
        simp only [↓reduceIte] at hok
        have h1 := stepMob_sound hlogB_lo hlogB_hi hlog_spec hv hst
        have h2 := ih st1 st' h1.1 hok
        exact ⟨h2.1, by omega⟩

theorem advanceMob_sound
    {roughMu : ℕ → ℤ} {logNatBounds56 : ℕ → ℕ × ℕ} {logBLo56 logBHi56 targetD : ℕ}
    (hlogB_lo : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hlog_spec : ∀ n, 1 ≤ n →
      ((logNatBounds56 n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
      (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logNatBounds56 n).2 : ℝ))
    {st st' : MobState} (hv : st.Valid roughMu)
    (hok : advanceMob roughMu logNatBounds56 logBLo56 logBHi56 targetD st = (true, st')) :
    st'.Valid roughMu ∧ st'.D = targetD := by
  unfold advanceMob at hok
  by_cases hle : st.D ≤ targetD
  · rw [if_pos hle] at hok
    have h := advanceMobLoop_sound hlogB_lo hlogB_hi hlog_spec (targetD - st.D) st st' hv hok
    exact ⟨h.1, by omega⟩
  · simp [hle] at hok

def nextNonZeroMuLoop (roughMu : ℕ → ℤ) : ℕ → ℕ → ℕ
  | 0, d => d
  | fuel + 1, d => if roughMu d ≠ 0 then d else nextNonZeroMuLoop roughMu fuel (d + 1)

theorem nextNonZeroMuLoop_spec (roughMu : ℕ → ℤ) :
    ∀ fuel d, d ≤ nextNonZeroMuLoop roughMu fuel d ∧
      ∀ k, d ≤ k → k < nextNonZeroMuLoop roughMu fuel d → roughMu k = 0 := by
  intro fuel
  induction fuel with
  | zero => intro d; dsimp [nextNonZeroMuLoop]; exact ⟨le_rfl, fun _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro d
    unfold nextNonZeroMuLoop
    by_cases hnz : roughMu d ≠ 0
    · rw [if_pos hnz]; exact ⟨le_rfl, fun _ h1 h2 => by omega⟩
    · rw [if_neg hnz]
      have h0 : roughMu d = 0 := by omega
      have hrec := ih (d + 1)
      refine ⟨by omega, fun k h1 h2 => ?_⟩
      by_cases hkd : k = d
      · subst hkd; exact h0
      · exact hrec.2 k (by omega) h2

end M847f.MobProfile

end

-- ==================== m847f_profctx_stream.lean ====================

noncomputable section

namespace M847f.ProfileCtxMod
open M847f.Const

open Finset


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

theorem word_mod_split {w l h : ℕ} (f : ℕ → ℕ) (hf : ∀ i < l + h, f i < 2 ^ w) :
    word (2 ^ w) (l + h) f % ((1 : ℕ) <<< (w * l)) = word (2 ^ w) l f ∧
    word (2 ^ w) (l + h) f >>> (w * l) = word (2 ^ w) h (fun j => f (l + j)) := by
  rw [word_split, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, ← pow_mul]
  have hlo : word (2 ^ w) l f < 2 ^ (w * l) := by
    rw [pow_mul]; exact word_bound _ _ _ (fun i hi => hf i (by omega))
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem word_sub_shr {w l h : ℕ} (f : ℕ → ℕ) (hf : ∀ i < l + h, f i < 2 ^ w) :
    word (2 ^ w) (l + h) f - ((word (2 ^ w) (l + h) f >>> (w * l)) <<< (w * l)) =
      word (2 ^ w) l f := by
  have hsp := word_mod_split (w := w) (l := l) (h := h) f hf
  rw [← hsp.1, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hd := Nat.div_add_mod (word (2 ^ w) (l + h) f) (2 ^ (w * l))
  rw [Nat.mul_comm] at hd; omega

theorem word_eq_zero_iff {b n : ℕ} (hb : 0 < b) (f : ℕ → ℕ) :
    word b n f = 0 ↔ ∀ i < n, f i = 0 := by
  unfold word
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have h0 := h i (Finset.mem_range.mpr hi)
    have hbp : b ^ i ≠ 0 := (Nat.pow_pos hb).ne'
    exact (Nat.mul_eq_zero.mp h0).resolve_right hbp
  · intro h i hi
    rw [h i (Finset.mem_range.mp hi), zero_mul]

structure ProfileCtx where
  b48 : ℕ
  b48sq : ℕ
  ones48 : ℕ
  guard48 : ℕ
  mask24_48 : ℕ
  mask24_48_4096 : ℕ

def ProfileCtx.Valid (pctx : ProfileCtx) : Prop :=
  pctx.b48 = 2 ^ 48 - 1 ∧
  pctx.b48sq = (2 ^ 48 - 1) * (2 ^ 48 - 1) ∧
  pctx.ones48 = word (2 ^ 48) 65536 (fun _ => 1) ∧
  pctx.guard48 = word (2 ^ 48) 65536 (fun _ => 2 ^ 47) ∧
  pctx.mask24_48 = word (2 ^ 48) 65536 (fun _ => 2 ^ 24 - 1) ∧
  pctx.mask24_48_4096 = word (2 ^ 48) 4096 (fun _ => 2 ^ 24 - 1)

def le48 (pctx : ProfileCtx) (w m : ℕ) : Bool :=
  let mv := pctx.ones48 * m
  ((pctx.guard48 + mv - w) &&& pctx.guard48) == pctx.guard48

end M847f.ProfileCtxMod

end

-- ==================== m7e_stream_profile.lean ====================

/-!
Self-contained Stage 2 & Stage 3 data-structure helpers (`M847f.StreamProfile`):
1. `Stream24`: monotonic cursor over `blockBins`-bin 24-bit words split once from a 60 MB chunk
   by `splitWord24`, avoiding repeated 60 MB shifts.
2. `ProfileCtx`, `profileBlock`, `profileTree`, `checkBands`: fast O(N log N) 24-bit chunk profiling
   with exact sum via two `% (2^48 - 1)`s and max certified via `all_le` on 48-bit lanes, plus
   O(N^2) list-zip convolution band check (`profileBandBound < 2^24`).
3. `pqTree24`: exact `(∑ f i, ∑ i * f i)` extraction on any 24-bit word via binary divide-and-conquer
   down to `≤ 8192` bins (`exactPQ48` on even & odd 48-bit lanes).
-/

noncomputable section

namespace M847f.StreamProfile
open M847f.Const

open Finset


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

theorem word_mod_split {w l h : ℕ} (f : ℕ → ℕ) (hf : ∀ i < l + h, f i < 2 ^ w) :
    word (2 ^ w) (l + h) f % ((1 : ℕ) <<< (w * l)) = word (2 ^ w) l f ∧
    word (2 ^ w) (l + h) f >>> (w * l) = word (2 ^ w) h (fun j => f (l + j)) := by
  rw [word_split, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, ← pow_mul]
  have hlo : word (2 ^ w) l f < 2 ^ (w * l) := by
    rw [pow_mul]; exact word_bound _ _ _ (fun i hi => hf i (by omega))
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem word_sub_shr {w l h : ℕ} (f : ℕ → ℕ) (hf : ∀ i < l + h, f i < 2 ^ w) :
    word (2 ^ w) (l + h) f - ((word (2 ^ w) (l + h) f >>> (w * l)) <<< (w * l)) =
      word (2 ^ w) l f := by
  have hsp := word_mod_split (w := w) (l := l) (h := h) f hf
  rw [← hsp.1, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hd := Nat.div_add_mod (word (2 ^ w) (l + h) f) (2 ^ (w * l))
  rw [Nat.mul_comm] at hd; omega

theorem word_subslice {w off len N : ℕ} (f : ℕ → ℕ) (hfit : off + len ≤ N)
    (hf : ∀ i < N, f i < 2 ^ w) :
    (word (2 ^ w) N f >>> (w * off)) % ((1 : ℕ) <<< (w * len)) =
      word (2 ^ w) len (fun i => f (off + i)) := by
  have hN1 : N = off + (N - off) := by omega
  have h1 := (word_mod_split (w := w) (l := off) (h := N - off) f (by intro i hi; apply hf; omega)).2
  rw [← hN1] at h1
  rw [h1]
  have hN2 : N - off = len + (N - off - len) := by omega
  have h2 := (word_mod_split (w := w) (l := len) (h := N - off - len) (fun j => f (off + j))
    (by intro i hi; apply hf; omega)).1
  rwa [← hN2] at h2

/-- Structural-fuel binary-tree split of `word (2^24) (nBlocks * blockBins) f` into `nBlocks` blocks. -/
def splitWord24Fuel (blockBins : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | _, 1, w => [w]
  | 0, _, _ => []
  | fuel + 1, n + 2, w =>
      let half := (n + 2) / 2
      let shift := 24 * blockBins * half
      let hi := w >>> shift
      let lo := w - (hi <<< shift)
      splitWord24Fuel blockBins fuel half lo ++ splitWord24Fuel blockBins fuel (n + 2 - half) hi

def splitWord24 (blockBins n w : ℕ) : List ℕ := splitWord24Fuel blockBins 12 n w

theorem splitWord24Fuel_spec (blockBins : ℕ) (f : ℕ → ℕ) :
    ∀ (fuel n base : ℕ), n ≤ 2 ^ fuel →
      (∀ i < n * blockBins, f (base + i) < 2 ^ 24) →
      let xs := splitWord24Fuel blockBins fuel n (word (2 ^ 24) (n * blockBins) (fun i => f (base + i)))
      xs.length = n ∧
      ∀ k < n, xs.getD k 0 = word (2 ^ 24) blockBins (fun r => f (base + k * blockBins + r)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n base hle hf
    match n with
    | 0 => simp [splitWord24Fuel]
    | 1 =>
      simp only [splitWord24Fuel, List.length_singleton, Nat.one_mul, true_and]
      intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp [List.getD]
    | m + 2 => omega
  | succ fuel ih =>
    intro n base hle hf
    match n with
    | 0 => simp [splitWord24Fuel]
    | 1 =>
      simp only [splitWord24Fuel, List.length_singleton, Nat.one_mul, true_and]
      intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp [List.getD]
    | m + 2 =>
      let half := (m + 2) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have hh1 : half ≤ 2 ^ fuel := by dsimp [half]; omega
      have hh2 : m + 2 - half ≤ 2 ^ fuel := by dsimp [half]; omega
      have hlen : (m + 2) * blockBins = half * blockBins + (m + 2 - half) * blockBins := by
        rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
      have hsh : 24 * blockBins * half = 24 * (half * blockBins) := by ring
      have hsplit := word_mod_split (w := 24) (l := half * blockBins) (h := (m + 2 - half) * blockBins)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      have hlo := word_sub_shr (w := 24) (l := half * blockBins) (h := (m + 2 - half) * blockBins)
        (fun i => f (base + i)) (by intro i hi; apply hf; omega)
      simp only [splitWord24Fuel]
      rw [hlen, hsh, hlo, hsplit.2]
      have hhi_eq : word (2 ^ 24) ((m + 2 - half) * blockBins) (fun j => f (base + (half * blockBins + j))) =
          word (2 ^ 24) ((m + 2 - half) * blockBins) (fun j => f (base + half * blockBins + j)) := by
        apply word_congr; intro j _; rw [Nat.add_assoc]
      rw [hhi_eq]
      have h1 := ih half base hh1 (fun i hi => hf i (by omega))
      have h2 := ih (m + 2 - half) (base + half * blockBins) hh2 (fun i hi => by
        have := hf (half * blockBins + i) (by omega)
        rwa [← Nat.add_assoc] at this)
      dsimp only at h1 h2
      constructor
      · rw [List.length_append, h1.1, h2.1]; dsimp [half]; omega
      · intro k hk
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
        by_cases hkh : k < half
        · have hlt : k < (splitWord24Fuel blockBins fuel half (word (2 ^ 24) (half * blockBins) fun i => f (base + i))).length := by
            rw [h1.1]; exact hkh
          rw [ite_eq_left hlt]
          have := h1.2 k hkh
          simpa only [List.getD_eq_getElem?_getD] using this
        · have hlt : ¬ k < (splitWord24Fuel blockBins fuel half (word (2 ^ 24) (half * blockBins) fun i => f (base + i))).length := by
            rw [h1.1]; exact hkh
          rw [ite_eq_right hlt, h1.1]
          have := h2.2 (k - half) (by omega)
          simp only [List.getD_eq_getElem?_getD] at this
          rw [this]
          apply word_congr; intro r _
          have hk_eq : base + half * blockBins + (k - half) * blockBins = base + k * blockBins := by
            rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
          rw [hk_eq]

theorem splitWord24_spec (blockBins : ℕ) (f : ℕ → ℕ) (n base : ℕ) (hn : n ≤ 4096)
    (hf : ∀ i < n * blockBins, f (base + i) < 2 ^ 24) :
    let xs := splitWord24 blockBins n (word (2 ^ 24) (n * blockBins) (fun i => f (base + i)))
    xs.length = n ∧
    ∀ k < n, xs.getD k 0 = word (2 ^ 24) blockBins (fun r => f (base + k * blockBins + r)) :=
  splitWord24Fuel_spec blockBins f 12 n base (by omega) hf

def splitRange24 (blockBins startBlk nBlks : ℕ) (w : ℕ) : List ℕ :=
  let wSh := w >>> (24 * (startBlk * blockBins))
  let wCut := wSh - ((wSh >>> (24 * (nBlks * blockBins))) <<< (24 * (nBlks * blockBins)))
  splitWord24 blockBins nBlks wCut

theorem splitRange24_spec (blockBins startBlk nBlks totBlks base : ℕ) (f : ℕ → ℕ)
    (hsn : startBlk + nBlks ≤ totBlks) (hn : nBlks ≤ 4096)
    (hf : ∀ i < totBlks * blockBins, f (base + i) < 2 ^ 24) :
    let xs := splitRange24 blockBins startBlk nBlks (word (2 ^ 24) (totBlks * blockBins) (fun i => f (base + i)))
    xs.length = nBlks ∧
    ∀ k < nBlks, xs.getD k 0 = word (2 ^ 24) blockBins (fun r => f (base + startBlk * blockBins + k * blockBins + r)) := by
  have hlen1 : totBlks * blockBins = startBlk * blockBins + (totBlks - startBlk) * blockBins := by
    rw [← Nat.add_mul]; congr 1; omega
  have hsh := (word_mod_split (w := 24) (l := startBlk * blockBins) (h := (totBlks - startBlk) * blockBins)
    (fun i => f (base + i)) (fun i hi => hf i (by rw [hlen1]; exact hi))).2
  rw [← hlen1] at hsh
  have hlen2 : (totBlks - startBlk) * blockBins = nBlks * blockBins + (totBlks - startBlk - nBlks) * blockBins := by
    rw [← Nat.add_mul]; congr 1; omega
  have hcut := word_sub_shr (w := 24) (l := nBlks * blockBins) (h := (totBlks - startBlk - nBlks) * blockBins)
    (fun j => f (base + (startBlk * blockBins + j)))
    (fun j hj => hf (startBlk * blockBins + j) (by rw [hlen1, hlen2]; omega))
  rw [← hlen2] at hcut
  dsimp only [splitRange24]
  rw [hsh, hcut]
  have hcongr : word (2 ^ 24) (nBlks * blockBins) (fun j => f (base + (startBlk * blockBins + j))) =
      word (2 ^ 24) (nBlks * blockBins) (fun j => f (base + startBlk * blockBins + j)) :=
    word_congr (fun j _ => by rw [Nat.add_assoc])
  rw [hcongr]
  exact splitWord24_spec blockBins f nBlks (base + startBlk * blockBins) hn
    (fun i hi => by
      have h1 := hf (startBlk * blockBins + i) (by rw [hlen1, hlen2]; omega)
      rwa [← Nat.add_assoc] at h1)

/-- Monotonic cursor over `blockBins`-bin 24-bit words for O(1) tile slicing. -/
structure Stream24 where
  blockBins : ℕ
  baseIdx : ℕ
  blocks : List ℕ

def Stream24.Valid (f : ℕ → ℕ) (st : Stream24) : Prop :=
  0 < st.blockBins ∧
  (∀ i, st.baseIdx ≤ i → i < st.baseIdx + st.blocks.length * st.blockBins → f i < 2 ^ 24) ∧
  ∀ k < st.blocks.length,
    st.blocks.getD k 0 = word (2 ^ 24) st.blockBins (fun r => f (st.baseIdx + k * st.blockBins + r))

def advanceBlocks (pos bb : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | base, [] => (base, [])
  | base, b :: bs =>
      if base + bb ≤ pos then advanceBlocks pos bb (base + bb) bs
      else (base, b :: bs)

def Stream24.advance (pos : ℕ) (st : Stream24) : Stream24 :=
  let res := advanceBlocks pos st.blockBins st.baseIdx st.blocks
  ⟨st.blockBins, res.1, res.2⟩

private theorem advanceBlocks_spec {f : ℕ → ℕ} {pos bb : ℕ} :
    ∀ (blocks : List ℕ) (base : ℕ),
      Stream24.Valid f ⟨bb, base, blocks⟩ → base ≤ pos →
      let res := advanceBlocks pos bb base blocks
      Stream24.Valid f ⟨bb, res.1, res.2⟩ ∧
      res.1 + res.2.length * bb = base + blocks.length * bb ∧
      res.1 ≤ pos ∧ (res.2 ≠ [] → pos < res.1 + bb) := by
  intro blocks
  induction blocks with
  | nil =>
    intro base hv hge
    simp [advanceBlocks, hv, hge]
  | cons b bs ih =>
    intro base hv hge
    unfold advanceBlocks
    by_cases hstep : base + bb ≤ pos
    · rw [ite_eq_left hstep]
      have hend : base + bb + bs.length * bb = base + (bs.length + 1) * bb := by ring
      have hv' : Stream24.Valid f ⟨bb, base + bb, bs⟩ := by
        refine ⟨hv.1, fun i hi1 hi2 => hv.2.1 i (by dsimp only at hi1 ⊢; omega) (by dsimp only at hi2 ⊢; simpa [List.length_cons, hend] using hi2), ?_⟩
        intro k hk
        have h := hv.2.2 (k + 1) (by simpa using Nat.succ_lt_succ hk)
        simp only [List.getD_cons_succ] at h
        rw [h]
        apply word_congr; intro r _
        have : base + (k + 1) * bb = base + bb + k * bb := by ring
        rw [this]
      have hrec := ih (base + bb) hv' hstep
      dsimp only at hrec ⊢
      refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
      simpa [List.length_cons, hend] using hrec.2.1
    · rw [ite_eq_right hstep]
      exact ⟨hv, rfl, hge, fun _ => by omega⟩

theorem Stream24.advance_spec {f : ℕ → ℕ} {pos : ℕ} (st : Stream24)
    (hv : st.Valid f) (hge : st.baseIdx ≤ pos) :
    let st' := st.advance pos
    st'.Valid f ∧ st'.blockBins = st.blockBins ∧
    st'.baseIdx + st'.blocks.length * st'.blockBins = st.baseIdx + st.blocks.length * st.blockBins ∧
    st'.baseIdx ≤ pos ∧ (st'.blocks ≠ [] → pos < st'.baseIdx + st'.blockBins) := by
  obtain ⟨bb, base, blocks⟩ := st
  have h := advanceBlocks_spec (f := f) (pos := pos) (bb := bb) blocks base hv hge
  dsimp only at h ⊢
  exact ⟨h.1, rfl, h.2.1, h.2.2.1, h.2.2.2⟩

def Stream24.slice (st : Stream24) (pos len : ℕ) : Stream24 × ℕ :=
  let st' := st.advance pos
  match st'.blocks with
  | [] => (st', 0)
  | cur :: rest =>
      let off := pos - st'.baseIdx
      if off + len ≤ st'.blockBins then
        (st', (cur >>> (24 * off)) % ((1 : ℕ) <<< (24 * len)))
      else
        let n1 := st'.blockBins - off
        let n2 := len - n1
        let lo := cur >>> (24 * off)
        let hi := rest.headD 0 % ((1 : ℕ) <<< (24 * n2))
        (st', lo + (hi <<< (24 * n1)))

theorem Stream24.slice_spec {f : ℕ → ℕ} {st : Stream24} {pos len : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ pos)
    (hlen : len ≤ st.blockBins)
    (hbound : pos + len ≤ st.baseIdx + st.blocks.length * st.blockBins) :
    let res := st.slice pos len
    res.1.Valid f ∧ res.1.blockBins = st.blockBins ∧
    res.1.baseIdx + res.1.blocks.length * res.1.blockBins = st.baseIdx + st.blocks.length * st.blockBins ∧
    res.1.baseIdx ≤ pos ∧
    res.2 = word (2 ^ 24) len (fun i => f (pos + i)) := by
  have hadv := Stream24.advance_spec st hv hge
  dsimp only at hadv
  unfold Stream24.slice
  dsimp only
  set st' := st.advance pos
  obtain ⟨hv', hbb', hend', hbase', hpos'⟩ := hadv
  cases hbl : st'.blocks with
  | nil =>
    dsimp only
    have hend0 := hend'
    rw [hbl, List.length_nil, Nat.zero_mul, Nat.add_zero] at hend0
    refine ⟨hv', hbb', hend', hbase', ?_⟩
    have hlen0 : len = 0 := by omega
    subst hlen0; simp [word]
  | cons cur rest =>
    dsimp only
    have hcur_eq : cur = word (2 ^ 24) st'.blockBins (fun r => f (st'.baseIdx + r)) := by
      have := hv'.2.2 0 (by rw [hbl]; simp)
      simpa [hbl, List.getD] using this
    have hcur_lt : ∀ r < st'.blockBins, f (st'.baseIdx + r) < 2 ^ 24 := fun r hr => by
      apply hv'.2.1 (st'.baseIdx + r) (by omega)
      rw [hbl, List.length_cons]
      have : 1 * st'.blockBins ≤ (rest.length + 1) * st'.blockBins :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hpos_lt : pos < st'.baseIdx + st'.blockBins := hpos' (by rw [hbl]; simp)
    let off := pos - st'.baseIdx
    have hoff_eq : st'.baseIdx + off = pos := by dsimp [off]; omega
    by_cases hfit : off + len ≤ st'.blockBins
    · rw [ite_eq_left hfit]; dsimp only
      refine ⟨hv', hbb', hend', hbase', ?_⟩
      rw [hcur_eq, word_subslice (w := 24) (off := off) (len := len) (N := st'.blockBins) _ hfit hcur_lt]
      apply word_congr; intro i _; rw [← Nat.add_assoc, hoff_eq]
    · rw [ite_eq_right hfit]; dsimp only
      refine ⟨hv', hbb', hend', hbase', ?_⟩
      let n1 := st'.blockBins - off
      let n2 := len - n1
      have hlen_split : len = n1 + n2 := by dsimp [n1, n2, off]; omega
      have hrest_ne : rest ≠ [] := by
        intro hnil
        rw [hbl, hnil] at hend'
        simp only [List.length_singleton, Nat.one_mul] at hend'
        omega
      cases hrest : rest with
      | nil => exact absurd hrest hrest_ne
      | cons nxt rest2 =>
        have hnxt_eq : nxt = word (2 ^ 24) st'.blockBins (fun r => f (st'.baseIdx + st'.blockBins + r)) := by
          have := hv'.2.2 1 (by rw [hbl, hrest]; simp)
          simpa [hbl, hrest, List.getD] using this
        have hnxt_lt : ∀ r < st'.blockBins, f (st'.baseIdx + st'.blockBins + r) < 2 ^ 24 := fun r hr => by
          apply hv'.2.1 (st'.baseIdx + st'.blockBins + r) (by omega)
          rw [hbl, hrest, List.length_cons, List.length_cons]
          have : 2 * st'.blockBins ≤ (rest2.length + 1 + 1) * st'.blockBins :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hn1_eq : st'.blockBins = off + n1 := by dsimp [n1, off]; omega
        have hlo : cur >>> (24 * off) = word (2 ^ 24) n1 (fun i => f (pos + i)) := by
          rw [hcur_eq]
          have hs := (word_mod_split (w := 24) (l := off) (h := n1) (fun r => f (st'.baseIdx + r))
            (by intro i hi; apply hcur_lt; omega)).2
          rw [← hn1_eq] at hs
          rw [hs]
          apply word_congr; intro i _; rw [← Nat.add_assoc, hoff_eq]
        have hn2_le : n2 ≤ st'.blockBins := by dsimp [n2, n1, off]; omega
        have hhi : nxt % ((1 : ℕ) <<< (24 * n2)) = word (2 ^ 24) n2 (fun i => f (pos + n1 + i)) := by
          rw [hnxt_eq]
          have hsb : st'.blockBins = n2 + (st'.blockBins - n2) := by omega
          have hs := (word_mod_split (w := 24) (l := n2) (h := st'.blockBins - n2)
            (fun r => f (st'.baseIdx + st'.blockBins + r)) (by intro i hi; apply hnxt_lt; omega)).1
          rw [← hsb] at hs
          rw [hs]
          apply word_congr; intro i _
          have : st'.baseIdx + st'.blockBins = pos + n1 := by dsimp [n1, off]; omega
          rw [this]
        simp only [List.headD_cons]
        rw [hlo, hhi, Nat.shiftLeft_eq, hlen_split, word_split, pow_mul]
        change word (2 ^ 24) n1 (fun i => f (pos + i)) +
            word (2 ^ 24) n2 (fun i => f (pos + n1 + i)) * (2 ^ 24) ^ n1 = _
        rw [mul_comm _ ((2 ^ 24) ^ n1)]
        congr 2
        apply word_congr; intro i _; rw [Nat.add_assoc]

/-- Pairwise convolution band sum via O(N^2) reversed-head list zip (no O(N) indexing!). -/
def pairMin (a b : ℕ × ℕ) : ℕ := min (a.1 * b.2) (a.2 * b.1)

def zipSum : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ
  | a :: as, b :: bs => pairMin a b + zipSum as bs
  | _, _ => 0

theorem zipSum_eq_sum :
    ∀ (xs ys : List (ℕ × ℕ)),
      zipSum xs ys = ∑ q ∈ range (min xs.length ys.length), pairMin (xs.getD q (0, 0)) (ys.getD q (0, 0)) := by
  intro xs
  induction xs with
  | nil => intro ys; simp [zipSum]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [zipSum]
    | cons y ys =>
      simp only [zipSum, List.length_cons]
      have hmin : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
      rw [hmin, Finset.sum_range_succ', ih ys, add_comm]
      simp [List.getD]

def checkBandsLoop (lim : ℕ) (psB : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, remA, revA, prevSum =>
      let (a, restA) := match remA with
        | [] => ((0, 0), [])
        | x :: xs => (x, xs)
      let revA' := a :: revA
      let curSum := zipSum revA' psB
      if curSum + prevSum < lim then
        checkBandsLoop lim psB rem restA revA' curSum
      else false

def checkBands (lim nOut : ℕ) (psA psB : List (ℕ × ℕ)) : Bool :=
  checkBandsLoop lim psB nOut psA [] 0

private def bandSumSpec (psA psB : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  ∑ p ∈ range (t + 1),
    if p < psA.length ∧ t - p < psB.length then
      pairMin (psA.getD p (0, 0)) (psB.getD (t - p) (0, 0))
    else 0

private theorem zipSum_rev_eq (psA psB : List (ℕ × ℕ)) (t : ℕ) (revA : List (ℕ × ℕ))
    (hlen : revA.length = t + 1)
    (hget : ∀ q ≤ t, revA.getD q (0, 0) = if t - q < psA.length then psA.getD (t - q) (0, 0) else (0, 0)) :
    zipSum revA psB = bandSumSpec psA psB t := by
  rw [zipSum_eq_sum, hlen]
  unfold bandSumSpec
  have hreidx : ∑ p ∈ range (t + 1),
        (if p < psA.length ∧ t - p < psB.length then
          pairMin (psA.getD p (0, 0)) (psB.getD (t - p) (0, 0))
        else 0) =
      ∑ q ∈ range (t + 1),
        (if t - q < psA.length ∧ q < psB.length then
          pairMin (psA.getD (t - q) (0, 0)) (psB.getD q (0, 0))
        else 0) := by
    refine Finset.sum_bij (fun p _ => t - p) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_range] at hp ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
    · intro q hq; simp only [Finset.mem_range] at hq
      exact ⟨t - q, Finset.mem_range.mpr (by omega), by omega⟩
    · intro p hp; simp only [Finset.mem_range] at hp
      have hsub : t - (t - p) = p := by omega
      rw [hsub]
  rw [hreidx]
  have hzero : ∀ q ∈ range (t + 1), q ∉ range (min (t + 1) psB.length) →
      (if t - q < psA.length ∧ q < psB.length then
        pairMin (psA.getD (t - q) (0, 0)) (psB.getD q (0, 0))
      else 0) = 0 := by
    intro q hq1 hq2
    simp only [Finset.mem_range] at hq1 hq2
    have hge : ¬ (q < psB.length) := by omega
    simp [hge]
  have hsub : range (min (t + 1) psB.length) ⊆ range (t + 1) := by
    intro q hq; simp only [Finset.mem_range] at hq ⊢; omega
  rw [← Finset.sum_subset hsub hzero]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [Finset.mem_range] at hq
  rw [hget q (by omega)]
  have hqB : q < psB.length := by omega
  by_cases hqA : t - q < psA.length
  · simp [hqA, hqB]
  · simp [hqA, pairMin]

private theorem checkBandsLoop_sound (lim : ℕ) (psA psB : List (ℕ × ℕ)) :
    ∀ (rem t : ℕ) (remA revA : List (ℕ × ℕ)) (prevSum : ℕ),
      remA = psA.drop t →
      revA.length = t →
      (∀ q < t, revA.getD q (0, 0) = if t - 1 - q < psA.length then psA.getD (t - 1 - q) (0, 0) else (0, 0)) →
      prevSum = (if t = 0 then 0 else bandSumSpec psA psB (t - 1)) →
      checkBandsLoop lim psB rem remA revA prevSum = true →
      ∀ s, t ≤ s → s < t + rem →
        bandSumSpec psA psB s + (if s = 0 then 0 else bandSumSpec psA psB (s - 1)) < lim := by
  intro rem
  induction rem with
  | zero => intro t _ _ _ _ _ _ _ _ s hs1 hs2; omega
  | succ rem ih =>
    intro t remA revA prevSum hrem hlen hrev hprev hok s hs1 hs2
    subst hrem
    unfold checkBandsLoop at hok
    have ha_eq : (match psA.drop t with | [] => ((0, 0), []) | x :: xs => (x, xs)) =
        (if t < psA.length then psA.getD t (0, 0) else (0, 0), psA.drop (t + 1)) := by
      by_cases ht : t < psA.length
      · have hcons : psA.drop t = psA[t] :: psA.drop (t + 1) := List.drop_eq_getElem_cons ht
        rw [hcons]; simp [ht, List.getD_eq_getElem?_getD]
      · have hnil : psA.drop t = [] := List.drop_eq_nil_of_le (by omega)
        have hnil2 : psA.drop (t + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil, hnil2]; simp [ht]
    rw [ha_eq] at hok
    dsimp only at hok
    let a := if t < psA.length then psA.getD t (0, 0) else (0, 0)
    have hrev' : ∀ q ≤ t, (a :: revA).getD q (0, 0) =
        if t - q < psA.length then psA.getD (t - q) (0, 0) else (0, 0) := by
      intro q hq
      cases q with
      | zero => simp [List.getD, a]
      | succ q =>
        simp only [List.getD_cons_succ]
        rw [hrev q (by omega)]
        have : t - 1 - q = t - (q + 1) := by omega
        rw [this]
    have hcur : zipSum (a :: revA) psB = bandSumSpec psA psB t :=
      zipSum_rev_eq psA psB t (a :: revA) (by simp [hlen]) hrev'
    change (if zipSum (a :: revA) psB + prevSum < lim then
      checkBandsLoop lim psB rem (psA.drop (t + 1)) (a :: revA) (zipSum (a :: revA) psB) else false) = true at hok
    by_cases hlt : zipSum (a :: revA) psB + prevSum < lim
    · rw [ite_eq_left hlt] at hok
      by_cases hst : s = t
      · subst hst; rw [← hcur, ← hprev]; exact hlt
      · exact ih (t + 1) (psA.drop (t + 1)) (a :: revA) (zipSum (a :: revA) psB) rfl
          (by simp [hlen]) (fun q hq => by simpa using hrev' q (by omega))
          (by simp [hcur]) hok s (by omega) (by omega)
    · rw [ite_eq_right hlt] at hok; simp at hok

theorem checkBands_sound {lim nOut : ℕ} {psA psB : List (ℕ × ℕ)}
    (hok : checkBands lim nOut psA psB = true) :
    ∀ t < nOut,
      (∑ p ∈ range (t + 1),
        if p < psA.length ∧ t - p < psB.length then
          min ((psA.getD p (0, 0)).1 * (psB.getD (t - p) (0, 0)).2)
              ((psA.getD p (0, 0)).2 * (psB.getD (t - p) (0, 0)).1)
        else 0) +
      (if t = 0 then 0 else
        ∑ p ∈ range t,
          if p < psA.length ∧ t - 1 - p < psB.length then
            min ((psA.getD p (0, 0)).1 * (psB.getD (t - 1 - p) (0, 0)).2)
                ((psA.getD p (0, 0)).2 * (psB.getD (t - 1 - p) (0, 0)).1)
          else 0) < lim := by
  intro t ht
  have h := checkBandsLoop_sound lim psA psB nOut 0 psA [] 0 (by simp) rfl (fun _ h => by omega) rfl hok t (by omega) (by omega)
  unfold bandSumSpec pairMin at h
  by_cases ht0 : t = 0
  · subst ht0; simpa using h
  · have ht1 : t - 1 + 1 = t := by omega
    simpa [ht0, ht1] using h

end M847f.StreamProfile

end

-- ==================== m7e_grid_glue.lean ====================


-- ==================== m847f_mono_bridge.lean ====================

noncomputable section

namespace M847f.MonotonicityBridge
open M847f.Const Finset

noncomputable def node (j : ℕ) : ℕ := ⌊Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ))⌋₊

theorem node_mono {a b : ℕ} (h : a ≤ b) : node a ≤ node b := by
  unfold node
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  linarith

theorem node_log_bounds {j : ℕ} (hj : jMin - 2 ≤ j) :
    ((j : ℝ) + 1 / 4) / (M : ℝ) ≤ Real.log (node j : ℝ) ∧
    Real.log (node j : ℝ) ≤ ((j : ℝ) + 3 / 4) / (M : ℝ) := by
  let E := Real.exp (((j : ℝ) + 1 / 2) / (M : ℝ))
  have hE_ge : (10 : ℝ) ^ 11 ≤ E := by
    dsimp [E]
    have hlog : Real.log ((10 : ℝ) ^ 11) ≤ ((j : ℝ) + 1 / 2) / (M : ℝ) := by
      have h10 : Real.log ((10 : ℝ) ^ 11) = 11 * Real.log 10 := by
        rw [Real.log_pow]; norm_num
      have hlog10 : Real.log 10 ≤ 2.31 := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2.31) 12
        have hnum : (10 : ℝ) ≤ ∑ k ∈ range 12, (2.31 : ℝ) ^ k / (k.factorial : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr (hnum.trans h)
      have hjR : (320516304 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hdiv : 11 * (2.31 : ℝ) ≤ ((320516304 : ℝ) + 1 / 2) / (M : ℝ) := by norm_num [M]
      have hmono : ((320516304 : ℝ) + 1 / 2) / (M : ℝ) ≤ ((j : ℝ) + 1 / 2) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [h10]; linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog
  have hE_pos : 0 < E := by linarith
  have hfl_le : (node j : ℝ) ≤ E := Nat.floor_le hE_pos.le
  have hfl_gt : E - 1 < (node j : ℝ) := by
    have := Nat.lt_floor_add_one E; change E < (node j : ℝ) + 1 at this; linarith
  have hnode_pos : (0 : ℝ) < (node j : ℝ) := by linarith
  constructor
  · rw [Real.le_log_iff_exp_le hnode_pos]
    have hstep : Real.exp (((j : ℝ) + 1 / 4) / (M : ℝ)) = E * Real.exp (-((1 / 4 : ℝ) / (M : ℝ))) := by
      dsimp [E]; rw [← Real.exp_add]; congr 1; ring
    rw [hstep]
    have hexp_inv : Real.exp (-((1 / 4 : ℝ) / (M : ℝ))) ≤ (1 + (1 / 4 : ℝ) / (M : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 / 4 : ℝ) / (M : ℝ))])
    have hnum : (1 + (1 / 4 : ℝ) / (M : ℝ))⁻¹ ≤ 1 - 1 / (10 : ℝ) ^ 11 := by norm_num [M]
    have h1 : E * Real.exp (-((1 / 4 : ℝ) / (M : ℝ))) ≤ E * (1 - 1 / (10 : ℝ) ^ 11) :=
      mul_le_mul_of_nonneg_left (hexp_inv.trans hnum) hE_pos.le
    have h2 : E * (1 - 1 / (10 : ℝ) ^ 11) ≤ E - 1 := by nlinarith [hE_ge]
    linarith
  · rw [Real.log_le_iff_le_exp hnode_pos]
    have hmono : E ≤ Real.exp (((j : ℝ) + 3 / 4) / (M : ℝ)) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hfl_le.trans hmono

private theorem log_ge_one_of_ge_three {a : ℝ} (ha : 3 ≤ a) : 1 ≤ Real.log a := by
  have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (he.trans ha)

private theorem div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hLa : 1 ≤ Real.log a := log_ge_one_of_ge_three ha
  have hLb : 1 ≤ Real.log b := log_ge_one_of_ge_three (ha.trans hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hlog_ba : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog_ba
  have h1 : a * (Real.log b - Real.log a) ≤ b - a := by
    have hm := mul_le_mul_of_nonneg_left hlog_ba ha0.le
    have heq : a * (b / a - 1) = b - a := by field_simp [ha0.ne']
    linarith
  nlinarith

private theorem rhs_up_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a + a / ((10080 : ℝ) * Real.log a) ≤ b + b / ((10080 : ℝ) * Real.log b) := by
  have h := div_log_mono ha hab
  have h1 : a / ((10080 : ℝ) * Real.log a) = (a / Real.log a) / 10080 := by ring
  have h2 : b / ((10080 : ℝ) * Real.log b) = (b / Real.log b) / 10080 := by ring
  rw [h1, h2]
  linarith [div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 10080)]

private theorem rhs_lo_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a - a / ((10080 : ℝ) * Real.log a) ≤ b - b / ((10080 : ℝ) * Real.log b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hLa : 1 ≤ Real.log a := log_ge_one_of_ge_three ha
  have hLb : 1 ≤ Real.log b := log_ge_one_of_ge_three (ha.trans hab)
  have hLmono : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have h1 : b / ((10080 : ℝ) * Real.log b) - a / ((10080 : ℝ) * Real.log a) ≤ (b - a) / 10080 := by
    have hstep1 : b / ((10080 : ℝ) * Real.log b) ≤ b / ((10080 : ℝ) * Real.log a) :=
      div_le_div_of_nonneg_left hb0.le (by positivity) (by linarith)
    have hstep2 : b / ((10080 : ℝ) * Real.log a) - a / ((10080 : ℝ) * Real.log a) =
        (b - a) / ((10080 : ℝ) * Real.log a) := by ring
    have hstep3 : (b - a) / ((10080 : ℝ) * Real.log a) ≤ (b - a) / 10080 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  linarith

theorem psi_upper_of_grid
    (hmin : node jMin ≤ 10 ^ 12)
    (hmax : 128000000000000 ≤ node jMax)
    (hgrid : ∀ r, 1 ≤ r → r < nGrid →
      Chebyshev.psi (node (jMin + 2 * r) : ℝ) ≤
        (node (jMin + 2 * r - 2) : ℝ) +
          (node (jMin + 2 * r - 2) : ℝ) / ((10080 : ℝ) * Real.log (node (jMin + 2 * r - 2) : ℝ))) :
    ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 128000000000000 →
      Chebyshev.psi (n : ℝ) - (n : ℝ) ≤ (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) := by
  intro n hn1 hn2
  have hex : ∃ r, 1 ≤ r ∧ r < nGrid ∧ n ≤ node (jMin + 2 * r) := by
    refine ⟨nGrid - 1, by decide, by decide, ?_⟩
    have hj : jMin + 2 * (nGrid - 1) = jMax := by decide
    rw [hj]; exact hn2.trans hmax
  classical
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  have hprev_le : node (jMin + 2 * r - 2) ≤ n := by
    by_cases hr1 : r = 1
    · have hj : jMin + 2 * r - 2 = jMin := by omega
      rw [hj]; exact hmin.trans hn1
    · by_contra hgt
      have hmin' := Nat.find_min hex (show r - 1 < r by omega)
      apply hmin'
      refine ⟨by omega, by omega, ?_⟩
      have hj : jMin + 2 * (r - 1) = jMin + 2 * r - 2 := by omega
      rw [hj]; omega
  have hprev_ge3 : (3 : ℝ) ≤ (node (jMin + 2 * r - 2) : ℝ) := by
    have hlog := (node_log_bounds (j := jMin + 2 * r - 2) (by omega)).1
    have hgt2 : (2 : ℝ) ≤ Real.log (node (jMin + 2 * r - 2) : ℝ) := by
      have hjR : (320516304 : ℝ) ≤ (jMin + 2 * r - 2 : ℕ) := by exact_mod_cast (show 320516304 ≤ jMin + 2 * r - 2 by dsimp [jMin]; omega)
      have hdiv : (2 : ℝ) ≤ ((320516304 : ℝ) + 1 / 4) / (M : ℝ) := by norm_num [M]
      have hmono : ((320516304 : ℝ) + 1 / 4) / (M : ℝ) ≤ (((jMin + 2 * r - 2 : ℕ) : ℝ) + 1 / 4) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hpos : (0 : ℝ) < (node (jMin + 2 * r - 2) : ℝ) := by
      by_contra hle
      have h0 : node (jMin + 2 * r - 2) = 0 := by
        have hleR : (node (jMin + 2 * r - 2) : ℝ) ≤ ((0 : ℕ) : ℝ) := by simpa using le_of_not_gt hle
        exact Nat.eq_zero_of_le_zero (Nat.cast_le.mp hleR)
      simp [h0] at hgt2; linarith
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact he2.trans ((Real.le_log_iff_exp_le hpos).mp hgt2)
  have hpsi_le : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi (node (jMin + 2 * r) : ℝ) :=
    Chebyshev.psi_mono (Nat.cast_le.mpr hr.2.2)
  have hcell := hgrid r hr.1 hr.2.1
  have hrhs := rhs_up_mono hprev_ge3 (Nat.cast_le.mpr hprev_le)
  linarith

theorem psi_lower_of_grid
    (hmin : node jMin ≤ 10 ^ 12)
    (hmax : 128000000000000 ≤ node jMax)
    (hgrid : ∀ r, r < nGrid - 1 →
      (node (jMin + 2 * r + 2) : ℝ) -
        (node (jMin + 2 * r + 2) : ℝ) / ((10080 : ℝ) * Real.log (node (jMin + 2 * r + 2) : ℝ)) ≤
      Chebyshev.psi (node (jMin + 2 * r) : ℝ)) :
    ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 128000000000000 →
      (n : ℝ) - Chebyshev.psi (n : ℝ) ≤ (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) := by
  intro n hn1 hn2
  have hex : ∃ r, r < nGrid - 1 ∧ n ≤ node (jMin + 2 * r + 2) := by
    refine ⟨nGrid - 2, by decide, ?_⟩
    have hj : jMin + 2 * (nGrid - 2) + 2 = jMax := by decide
    rw [hj]; exact hn2.trans hmax
  classical
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  have hcur_le : node (jMin + 2 * r) ≤ n := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.mul_zero, Nat.add_zero]; exact hmin.trans hn1
    · by_contra hgt
      have hmin' := Nat.find_min hex (show r - 1 < r by omega)
      apply hmin'
      refine ⟨by omega, ?_⟩
      have hj : jMin + 2 * (r - 1) + 2 = jMin + 2 * r := by omega
      rw [hj]; omega
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by
    have : 3 ≤ n := le_trans (by decide) hn1
    exact_mod_cast this
  have hpsi_ge : Chebyshev.psi (node (jMin + 2 * r) : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
    Chebyshev.psi_mono (Nat.cast_le.mpr hcur_le)
  have hcell := hgrid r hr.1
  have hrhs := rhs_lo_mono hn_ge3 (Nat.cast_le.mpr hr.2)
  linarith

end M847f.MonotonicityBridge

end

-- ==================== m847f_spread_stages.lean ====================

noncomputable section

namespace M847f.Spread96
open M847f.Const

open Finset


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_right (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp only [word, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp only [word, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

private theorem ones_word (s n : ℕ) (hs : 0 < s) :
    (((1 : ℕ) <<< (s * n)) - 1) / (((1 : ℕ) <<< s) - 1) = word (2 ^ s) n (fun _ => 1) := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  have hb : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have eq : word (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) + 1 = (2 ^ s) ^ n := by
    have rad : 2 ^ s - 1 + 1 = 2 ^ s := by omega
    induction n with
    | zero => simp [word]
    | succ n ih =>
      have next : word (2 ^ s) (n + 1) (fun _ => 1) = word (2 ^ s) n (fun _ => 1) + (2 ^ s) ^ n := by
        simp [word, Finset.sum_range_succ]
      rw [next, pow_succ]
      calc
        _ = (word (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) + 1) + (2 ^ s) ^ n * (2 ^ s - 1) := by ring
        _ = (2 ^ s) ^ n * (2 ^ s - 1 + 1) := by rw [ih]; ring
        _ = _ := by rw [rad]
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

/-- General O(log n) lane spreader: reverses `compactLoop`, turning `word (2^Win) (2^D) f`
into `word (2^Wout) (2^D) f` (`0 < Win <= Wout`) in `D` steps (top-down from `k = D - 1` down to `0`). -/
def spreadMask (Win Wout D k : ℕ) : ℕ :=
  let nBlocks := (1 : ℕ) <<< (D - 1 - k)
  let stride := Wout * ((1 : ℕ) <<< (k + 1))
  let width := Win * ((1 : ℕ) <<< k)
  let cap := (1 : ℕ) <<< (stride * nBlocks)
  let ones := (cap - 1) / (((1 : ℕ) <<< stride) - 1)
  ones * (((1 : ℕ) <<< width) - 1)

def spreadStep (Win Wout k m x : ℕ) : ℕ :=
  let lo := x &&& m
  let hi := (x >>> (Win * ((1 : ℕ) <<< k))) &&& m
  lo ||| (hi <<< (Wout * ((1 : ℕ) <<< k)))

def spreadLoop (Win Wout : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | k, m :: ms, x => spreadLoop Win Wout (k - 1) ms (spreadStep Win Wout k m x)

private theorem word_testBit {w n i j : ℕ} (f : ℕ → ℕ) (hf : ∀ r < n, f r < 2 ^ w)
    (hi : i < n) (hj : j < w) :
    (word (2 ^ w) n f).testBit (w * i + j) = (f i).testBit j := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound (2 ^ w) i f (fun r hr => hf r (by omega))
  have v := hf i hi
  have bp : 0 < (2 ^ w) ^ i := Nat.pow_pos (Nat.two_pow_pos w)
  have hdig : (word (2 ^ w) n f / (2 ^ w) ^ i) % 2 ^ w = f i := by
    rw [eq, word_split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, word_split]
    simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one,
      pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]
  have h := congrArg (fun z : ℕ => z.testBit j) hdig
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow] at h
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true, Bool.true_and] using h

private theorem high_bit {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : w * n ≤ t) :
    (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

private theorem word_eq_of_testBit {w n x : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hlo : ∀ i < n, ∀ j < w, x.testBit (w * i + j) = (f i).testBit j)
    (hhi : ∀ t, w * n ≤ t → x.testBit t = false) :
    x = word (2 ^ w) n f := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w * n
  · let i := t / w
    let j := t % w
    have hi : i < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
    have hj : j < w := Nat.mod_lt _ hw
    have eq : w * i + j = t := Nat.div_add_mod t w
    rw [← eq, hlo i hi j hj, word_testBit f hf hi hj]
  · rw [hhi t (by omega), high_bit f hf (by omega)]

private theorem word_and {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i) := by
  have hfg : ∀ i < n, (f i &&& g i) < 2 ^ w := fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply word_eq_of_testBit hw _ hfg
  · intro i hi j hj
    rw [Nat.testBit_and, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_and]
  · intro t ht
    rw [Nat.testBit_and, high_bit f hf ht, Bool.false_and]

private theorem word_or {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ||| word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ||| g i) := by
  have hfg : ∀ i < n, (f i ||| g i) < 2 ^ w := fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)
  apply word_eq_of_testBit hw _ hfg
  · intro i hi j hj
    rw [Nat.testBit_or, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_or]
  · intro t ht
    rw [Nat.testBit_or, high_bit f hf ht, high_bit g hg ht, Bool.false_or]

private theorem word_shr_and {w n s k : ℕ} (hw : 0 < w) (hsk : s + k ≤ w) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) :
    ((word (2 ^ w) n f) >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ k - 1) =
      word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ k) := by
  have hm : ∀ i < n, 2 ^ k - 1 < 2 ^ w := fun _ _ => by
    have : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hout : ∀ i < n, (f i >>> s) % 2 ^ k < 2 ^ w := fun _ _ =>
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  apply word_eq_of_testBit hw _ hout
  · intro i hi j hj
    rw [Nat.testBit_and, Nat.testBit_shiftRight, word_testBit _ hm hi hj,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hjk : j < k
    · have heq : s + (w * i + j) = w * i + (s + j) := by omega
      rw [heq, word_testBit f hf hi (by omega)]
      simp [hjk]
    · simp [hjk]
  · intro t ht
    rw [Nat.testBit_and, high_bit _ hm ht, Bool.and_false]

private theorem testBit_add_two_pow_mul_of_lt {a b k j : ℕ} (_ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k * b).testBit j = a.testBit j := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  have hdiv : (a + 2 ^ k * b) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) * b := by
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (k - j) * b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
  obtain ⟨m, hm⟩ := heven
  rw [hm, Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
    Nat.add_mul_mod_self_left]

private theorem testBit_add_two_pow_mul_of_ge {a b k j : ℕ} (ha : a < 2 ^ k) (hj : k ≤ j) :
    (a + 2 ^ k * b).testBit j = b.testBit (j - k) := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem spreadStep_spec {Win Wout D k : ℕ} (hWin : 0 < Win) (hW : Win ≤ Wout) (hk : k < D)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ D, f i < 2 ^ Win) :
    let m := spreadMask Win Wout D k
    let x := word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - (k + 1)))
      (fun j => word (2 ^ Win) (2 ^ (k + 1)) (fun u => f (2 ^ (k + 1) * j + u)))
    spreadStep Win Wout k m x =
      word (2 ^ (Wout * 2 ^ k)) (2 ^ (D - k))
        (fun j => word (2 ^ Win) (2 ^ k) (fun u => f (2 ^ k * j + u))) := by
  intro m x
  have hWout : 0 < Wout := lt_of_lt_of_le hWin hW
  have hpow_n : 2 ^ (D - k) = 2 * 2 ^ (D - (k + 1)) := by
    rw [show D - k = (D - (k + 1)) + 1 by omega, pow_succ, mul_comm]
  have hlen : D - 1 - k = D - (k + 1) := by omega
  have hpow_w : Wout * 2 ^ (k + 1) = Wout * 2 ^ k + Wout * 2 ^ k := by rw [pow_succ]; ring
  have hWpow : Win * 2 ^ k ≤ Wout * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hW
  let B := fun j => word (2 ^ Win) (2 ^ k) (fun u => f (2 ^ k * j + u))
  have hB_lt : ∀ j < 2 ^ (D - k), B j < 2 ^ (Win * 2 ^ k) := fun j hj => by
    rw [pow_mul]
    apply word_bound (2 ^ Win) (2 ^ k) _
    intro u hu
    apply hf
    have hmul : 2 ^ k * j + u < 2 ^ k * (j + 1) := by rw [Nat.mul_succ]; omega
    have hj1 : j + 1 ≤ 2 ^ (D - k) := by omega
    have hpowD : 2 ^ k * 2 ^ (D - k) = 2 ^ D := by rw [← pow_add]; congr 1; omega
    have hle : 2 ^ k * (j + 1) ≤ 2 ^ k * 2 ^ (D - k) := Nat.mul_le_mul_left _ hj1
    omega
  have hB_ltW : ∀ j < 2 ^ (D - k), B j < 2 ^ (Wout * 2 ^ k) := fun j hj =>
    lt_of_lt_of_le (hB_lt j hj) (Nat.pow_le_pow_right (by decide : 0 < 2) hWpow)
  have hblock_eq : ∀ j < 2 ^ (D - (k + 1)),
      word (2 ^ Win) (2 ^ (k + 1)) (fun u => f (2 ^ (k + 1) * j + u)) =
      B (2 * j) + B (2 * j + 1) * 2 ^ (Win * 2 ^ k) := by
    intro j _
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega, word_split, pow_mul]
    dsimp [B]
    congr 1
    · apply word_congr; intro u _; congr 1; ring
    · rw [mul_comm]; congr 1; apply word_congr; intro u _; congr 1; ring
  have hx_eq : x = word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - (k + 1)))
      (fun j => B (2 * j) + B (2 * j + 1) * 2 ^ (Win * 2 ^ k)) := by
    dsimp [x]; exact word_congr hblock_eq
  have hm_word : m = word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun _ => 2 ^ (Win * 2 ^ k) - 1) := by
    dsimp [m, spreadMask]
    rw [hlen, ones_word (Wout * ((1 : ℕ) <<< (k + 1))) ((1 : ℕ) <<< (D - (k + 1)))
      (by simp [Nat.one_shiftLeft]; positivity)]
    simp only [Nat.one_shiftLeft]
    rw [word_mul_right]
    apply word_congr; intro _ _; simp
  have hblk_lt : ∀ j < 2 ^ (D - (k + 1)),
      B (2 * j) + B (2 * j + 1) * 2 ^ (Win * 2 ^ k) < 2 ^ (Wout * 2 ^ (k + 1)) := by
    intro j hj
    have h0 := hB_lt (2 * j) (by rw [hpow_n]; omega)
    have h1 := hB_lt (2 * j + 1) (by rw [hpow_n]; omega)
    have hsum : B (2 * j) + B (2 * j + 1) * 2 ^ (Win * 2 ^ k) < 2 ^ (Win * 2 ^ (k + 1)) := by
      rw [show Win * 2 ^ (k + 1) = Win * 2 ^ k + Win * 2 ^ k by rw [pow_succ]; ring, pow_add]; nlinarith
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ hW))
  have hm_lt : ∀ j < 2 ^ (D - (k + 1)), 2 ^ (Win * 2 ^ k) - 1 < 2 ^ (Wout * 2 ^ (k + 1)) := fun _ _ => by
    have h1 : 2 ^ (Win * 2 ^ k) ≤ 2 ^ (Wout * 2 ^ (k + 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [hpow_w]; omega)
    have hpos : 0 < 2 ^ (Win * 2 ^ k) := Nat.two_pow_pos _
    omega
  unfold spreadStep; dsimp only
  have hlo : x &&& m = word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun j => B (2 * j)) := by
    rw [hx_eq, hm_word, word_and (by positivity) _ _ hblk_lt hm_lt]
    apply word_congr; intro j hj
    have h0 := hB_lt (2 * j) (by rw [hpow_n]; omega)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (B (2 * j + 1)),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hhi : (x >>> (Win * ((1 : ℕ) <<< k))) &&& m =
      word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun j => B (2 * j + 1)) := by
    rw [Nat.one_shiftLeft, hx_eq, hm_word]
    have hsk : Win * 2 ^ k + Win * 2 ^ k ≤ Wout * 2 ^ (k + 1) := by rw [hpow_w]; omega
    rw [word_shr_and (by positivity) hsk _ hblk_lt]
    apply word_congr; intro j hj
    have h0 := hB_lt (2 * j) (by rw [hpow_n]; omega)
    have h1 := hB_lt (2 * j + 1) (by rw [hpow_n]; omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (B (2 * j + 1)), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt h0, Nat.zero_add, Nat.mod_eq_of_lt h1]
  have hhi_shl : ((x >>> (Win * ((1 : ℕ) <<< k))) &&& m) <<< (Wout * ((1 : ℕ) <<< k)) =
      word (2 ^ (Wout * 2 ^ (k + 1))) (2 ^ (D - (k + 1))) (fun j => B (2 * j + 1) * 2 ^ (Wout * 2 ^ k)) := by
    rw [hhi, Nat.one_shiftLeft, Nat.shiftLeft_eq, word_mul_right]
  rw [hlo, hhi_shl, word_or (by positivity)]
  · have hpair_lt : ∀ j < 2 ^ (D - (k + 1)),
        (B (2 * j) ||| B (2 * j + 1) * 2 ^ (Wout * 2 ^ k)) < 2 ^ (Wout * 2 ^ (k + 1)) := by
      intro j hj
      have h0 := hB_ltW (2 * j) (by rw [hpow_n]; omega)
      have h1 := hB_ltW (2 * j + 1) (by rw [hpow_n]; omega)
      apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [hpow_w]; omega))
      · rw [hpow_w, pow_add]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    have hor_eq : ∀ j < 2 ^ (D - (k + 1)),
        B (2 * j) ||| B (2 * j + 1) * 2 ^ (Wout * 2 ^ k) =
        B (2 * j) + B (2 * j + 1) * 2 ^ (Wout * 2 ^ k) := by
      intro j hj
      have h0 := hB_ltW (2 * j) (by rw [hpow_n]; omega)
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_or, Nat.mul_comm (B (2 * j + 1))]
      by_cases hu : u < Wout * 2 ^ k
      · rw [testBit_add_two_pow_mul_of_lt h0 hu, Nat.testBit_two_pow_mul]
        have hnot : ¬ (Wout * 2 ^ k ≤ u) := by omega
        simp [hnot]
      · have hge : Wout * 2 ^ k ≤ u := by omega
        rw [testBit_add_two_pow_mul_of_ge h0 hge, Nat.testBit_two_pow_mul,
          Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
        simp [hge]
    rw [word_congr hor_eq]
    apply word_eq_of_testBit (w := Wout * 2 ^ k) (by positivity) B hB_ltW
    · intro j hj t ht
      have hdiv_lt : j / 2 < 2 ^ (D - (k + 1)) := by rw [hpow_n] at hj; omega
      have hpair_lt' : ∀ r < 2 ^ (D - (k + 1)),
          B (2 * r) + B (2 * r + 1) * 2 ^ (Wout * 2 ^ k) < 2 ^ (Wout * 2 ^ (k + 1)) := fun r hr => by
        rw [← hor_eq r hr]; exact hpair_lt r hr
      by_cases heven : j % 2 = 0
      · have hj2 : 2 * (j / 2) = j := by omega
        have heq : Wout * 2 ^ k * j + t = Wout * 2 ^ (k + 1) * (j / 2) + t := by
          rw [pow_succ]; nlinarith
        rw [heq, word_testBit _ hpair_lt' hdiv_lt (by rw [hpow_w]; omega),
          Nat.mul_comm (B (2 * (j / 2) + 1)), testBit_add_two_pow_mul_of_lt (hB_ltW _ (by rw [hj2]; exact hj)) ht, hj2]
      · have hj2 : 2 * (j / 2) + 1 = j := by omega
        have heq : Wout * 2 ^ k * j + t = Wout * 2 ^ (k + 1) * (j / 2) + (Wout * 2 ^ k + t) := by
          rw [pow_succ]; nlinarith
        rw [heq, word_testBit _ hpair_lt' hdiv_lt (by rw [hpow_w]; omega),
          Nat.mul_comm (B (2 * (j / 2) + 1)),
          testBit_add_two_pow_mul_of_ge (hB_ltW _ (by rw [hpow_n]; omega)) (by omega)]
        simp [hj2]
    · intro t ht
      have hpair_lt' : ∀ r < 2 ^ (D - (k + 1)),
          B (2 * r) + B (2 * r + 1) * 2 ^ (Wout * 2 ^ k) < 2 ^ (Wout * 2 ^ (k + 1)) := fun r hr => by
        rw [← hor_eq r hr]; exact hpair_lt r hr
      apply high_bit _ hpair_lt'
      have : Wout * 2 ^ (k + 1) * 2 ^ (D - (k + 1)) = Wout * 2 ^ k * 2 ^ (D - k) := by
        rw [hpow_n, pow_succ]; ring
      omega
  · intro j hj
    exact lt_of_lt_of_le (hB_ltW (2 * j) (by rw [hpow_n]; omega))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [hpow_w]; omega))
  · intro j hj
    have h1 := hB_ltW (2 * j + 1) (by rw [hpow_n]; omega)
    rw [hpow_w, pow_add]
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)

/-- Fast O(1) bitMask10: lane `v < 1024` holds `2^40 - 1` iff bit `b` of `v` is 1. -/
def bitMask10 (b : ℕ) : ℕ :=
  let block := ((((1 : ℕ) <<< (96 * ((1 : ℕ) <<< b))) - 1) / (((1 : ℕ) <<< 96) - 1)) * (((1 : ℕ) <<< 40) - 1)
  let stride := 96 * ((1 : ℕ) <<< (b + 1))
  let reps := (1 : ℕ) <<< (9 - b)
  let repOnes := (((1 : ℕ) <<< (stride * reps)) - 1) / (((1 : ℕ) <<< stride) - 1)
  (block <<< (96 * ((1 : ℕ) <<< b))) * repOnes

def mulIndex10 (bm0 bm1 bm2 bm3 bm4 bm5 bm6 bm7 bm8 bm9 x : ℕ) : ℕ :=
  ((x &&& bm0)) +
  (((x &&& bm1)) <<< 1) +
  (((x &&& bm2)) <<< 2) +
  (((x &&& bm3)) <<< 3) +
  (((x &&& bm4)) <<< 4) +
  (((x &&& bm5)) <<< 5) +
  (((x &&& bm6)) <<< 6) +
  (((x &&& bm7)) <<< 7) +
  (((x &&& bm8)) <<< 8) +
  (((x &&& bm9)) <<< 9)

theorem bitMask10_eq {b : ℕ} (hb : b < 10) :
    bitMask10 b = word (2 ^ 96) 1024 (fun v => if v.testBit b then 2 ^ 40 - 1 else 0) := by
  unfold bitMask10; dsimp only
  rw [ones_word 96 ((1 : ℕ) <<< b) (by decide),
    ones_word (96 * ((1 : ℕ) <<< (b + 1))) ((1 : ℕ) <<< (9 - b)) (by simp [Nat.one_shiftLeft])]
  simp only [Nat.one_shiftLeft]
  rw [word_mul_right]
  have hblock_lt : word (2 ^ 96) (2 ^ b) (fun _ => 1 * (2 ^ 40 - 1)) < 2 ^ (96 * 2 ^ b) := by
    rw [pow_mul]; exact word_bound _ _ _ (fun _ _ => by decide)
  let B := word (2 ^ 96) (2 ^ b) (fun _ => 1 * (2 ^ 40 - 1))
  have hBshl_lt : B <<< (96 * 2 ^ b) < 2 ^ (96 * 2 ^ (b + 1)) := by
    rw [Nat.shiftLeft_eq, show 96 * 2 ^ (b + 1) = 96 * 2 ^ b + 96 * 2 ^ b by rw [pow_succ]; ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hblock_lt (Nat.two_pow_pos _)
  rw [word_mul_left]
  apply word_eq_of_testBit (w := 96) (by decide) _ (fun v _ => by split_ifs <;> decide)
  · intro v hv j hj
    have hdiv_lt : v / 2 ^ (b + 1) < 2 ^ (9 - b) := by
      have hpow : 2 ^ (b + 1) * 2 ^ (9 - b) = 1024 := by rw [← pow_add]; rw [show b + 1 + (9 - b) = 10 by omega]; decide
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [mul_comm, hpow]; exact hv)
    have hrem_lt : v % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have heq : 96 * v + j = 96 * 2 ^ (b + 1) * (v / 2 ^ (b + 1)) + (96 * (v % 2 ^ (b + 1)) + j) := by
      have := Nat.div_add_mod v (2 ^ (b + 1))
      nlinarith
    have hoff_lt : 96 * (v % 2 ^ (b + 1)) + j < 96 * 2 ^ (b + 1) := by nlinarith
    rw [heq, word_testBit _ (fun _ _ => by rw [mul_one]; exact hBshl_lt) hdiv_lt hoff_lt, mul_one,
      Nat.testBit_shiftLeft]
    have hbit_iff : v.testBit b = decide (2 ^ b ≤ v % 2 ^ (b + 1)) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
      have h1 : (v / 2 ^ b) % 2 = (v % 2 ^ (b + 1)) / 2 ^ b := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [h1]
      have hq : (v % 2 ^ (b + 1)) / 2 ^ b < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (by rw [show 2 * 2 ^ b = 2 ^ (b + 1) by rw [pow_succ, mul_comm]]; exact hrem_lt)
      by_cases hge : 2 ^ b ≤ v % 2 ^ (b + 1)
      · have : (v % 2 ^ (b + 1)) / 2 ^ b = 1 := by
          have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).mpr (show 1 * 2 ^ b ≤ v % 2 ^ (b + 1) by rw [one_mul]; exact hge)
          omega
        simp [hge, this]
      · have : (v % 2 ^ (b + 1)) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
        simp [hge, this]
    rw [hbit_iff]
    by_cases hge : 2 ^ b ≤ v % 2 ^ (b + 1)
    · have hge96 : 96 * 2 ^ b ≤ 96 * (v % 2 ^ (b + 1)) + j := by nlinarith
      have hsub : 96 * (v % 2 ^ (b + 1)) + j - 96 * 2 ^ b = 96 * (v % 2 ^ (b + 1) - 2 ^ b) + j := by
        have := Nat.sub_add_cancel hge; omega
      have hidx : v % 2 ^ (b + 1) - 2 ^ b < 2 ^ b := by rw [pow_succ] at hrem_lt; omega
      simp only [hge, decide_true, Bool.true_and, ↓reduceIte, hge96]
      rw [hsub, word_testBit _ (fun _ _ => by decide) hidx hj, one_mul]
    · have hlt96 : ¬ 96 * 2 ^ b ≤ 96 * (v % 2 ^ (b + 1)) + j := by nlinarith
      simp [hge, hlt96]
  · intro t ht
    apply high_bit _ (fun _ _ => by rw [mul_one]; exact hBshl_lt)
    have hpow : 2 ^ (b + 1) * 2 ^ (9 - b) = 1024 := by
      rw [← pow_add, show b + 1 + (9 - b) = 10 by omega]; decide
    nlinarith

theorem mulIndex10_spec (f : ℕ → ℕ) (hf : ∀ v < 1024, f v < 2 ^ 40) :
    mulIndex10 (bitMask10 0) (bitMask10 1) (bitMask10 2) (bitMask10 3) (bitMask10 4)
      (bitMask10 5) (bitMask10 6) (bitMask10 7) (bitMask10 8) (bitMask10 9)
      (word (2 ^ 96) 1024 f) = word (2 ^ 96) 1024 (fun v => v * f v) := by
  have hterm (b : ℕ) (hb : b < 10) :
      ((word (2 ^ 96) 1024 f &&& bitMask10 b) <<< b) =
      word (2 ^ 96) 1024 (fun v => if v.testBit b then f v * 2 ^ b else 0) := by
    rw [bitMask10_eq hb, word_and (by decide) f _ (fun v hv => lt_trans (hf v hv) (by decide))
      (fun _ _ => by split_ifs <;> decide), Nat.shiftLeft_eq, word_mul_right]
    apply word_congr
    intro v hv
    cases hbit : v.testBit b
    · simp
    · simp only [↓reduceIte]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf v hv)]
  unfold mulIndex10
  have h0 : word (2 ^ 96) 1024 f &&& bitMask10 0 =
      word (2 ^ 96) 1024 (fun v => if v.testBit 0 then f v * 2 ^ 0 else 0) := by
    simpa using hterm 0 (by decide)
  rw [h0, hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide), hterm 4 (by decide),
    hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide), hterm 8 (by decide), hterm 9 (by decide)]
  simp only [word_add]
  apply word_congr
  intro v hv
  have hv_bits : v = ∑ b ∈ range 10, if v.testBit b then 2 ^ b else 0 := by
    have hsum : ∀ k, v % 2 ^ k = ∑ b ∈ range k, if v.testBit b then 2 ^ b else 0 := by
      intro k
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.mod_pow_succ, Nat.testBit,
          Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
        have h01 : (v / 2 ^ k) % 2 = 0 ∨ (v / 2 ^ k) % 2 = 1 := by omega
        rcases h01 with h0' | h1'
        · simp [h0']
        · simp [h1']
    have := hsum 10
    rwa [show (2 : ℕ) ^ 10 = 1024 by decide, Nat.mod_eq_of_lt hv] at this
  have hmul : v * f v = ∑ b ∈ range 10, if v.testBit b then f v * 2 ^ b else 0 := by
    conv_lhs => arg 1; rw [hv_bits]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs
    · ring
    · simp
  rw [hmul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

end M847f.Spread96

end

-- ==================== m7e_stage1_glue.lean ====================

/-!
Stage 1 pipeline glue (`M847f.Stage1`):
- `word_shift_insert`, `sum4_word96`, `compactLoop_spec`, `exactPQ96_row`,
- `sieveSlicesLoop` & `sieveSlicesLoop_spec`,
- `sieveRangeFuel` (parameterized by `rowLen`, `coarseLen` to avoid kernel constant unfolding) & `sieveRangeFuel_spec`,
- `coarse_log_bounds`, `coprime_wheel_ge53`, `wheelCount_B_eq`.
-/

noncomputable section

namespace M847f.Stage1
open M847f.Const

open Finset



theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (hle : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  apply word_congr; intro i hi; exact (Nat.sub_add_cancel (hle i hi)).symm

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp only [word, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

theorem word_mul_right (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp only [word, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

theorem word_pad_zero {b N M0 : ℕ} (hNM : N ≤ M0) (f : ℕ → ℕ) :
    word b N f = word b M0 (fun i => if i < N then f i else 0) := by
  have heq : M0 = N + (M0 - N) := by omega
  rw [heq, word_split]
  have h1 : word b N f = word b N (fun i => if i < N then f i else 0) :=
    word_congr (fun i hi => by simp [hi])
  have h2 : word b (M0 - N) (fun j => if N + j < N then f (N + j) else 0) = 0 := by
    unfold word; apply Finset.sum_eq_zero; intro j _; simp
  rw [h1, h2, Nat.mul_zero, Nat.add_zero]

/-- Shifting a `w`-bit word left by one lane and inserting `v0` at lane 0 (`0 < n`). -/
theorem word_shift_insert {w n : ℕ} (hn : 0 < n) (v0 : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) :
    v0 + ((word (2 ^ w) n f <<< w) % ((1 : ℕ) <<< (w * n))) =
      word (2 ^ w) n (fun i => if i = 0 then v0 else f (i - 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    have hsplit : word (2 ^ w) (m + 1) f = word (2 ^ w) m f + (2 ^ w) ^ m * f m := by
      simp [word, Finset.sum_range_succ, mul_comm]
    have hlo_lt : word (2 ^ w) m f * 2 ^ w < (2 ^ w) ^ (m + 1) := by
      have hb := word_bound (2 ^ w) m f (fun i hi => hf i (by omega))
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos w)
    have hmod : (word (2 ^ w) (m + 1) f <<< w) % ((1 : ℕ) <<< (w * (m + 1))) =
        2 ^ w * word (2 ^ w) m f := by
      rw [Nat.shiftLeft_eq, Nat.one_shiftLeft, pow_mul, hsplit, add_mul]
      have hmul : (2 ^ w) ^ m * f m * 2 ^ w = (2 ^ w) ^ (m + 1) * f m := by rw [pow_succ]; ring
      rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt, mul_comm]
    rw [hmod]
    have h01 : m + 1 = 1 + m := by omega
    rw [h01, word_split]
    simp only [word, Finset.range_one, Finset.sum_singleton, ↓reduceIte, pow_zero, Nat.mul_one, pow_one]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro j _; simp

/-- Summing 4 consecutive 96-bit lanes into one 384-bit lane. -/
theorem sum4_word96
    (h_and : ∀ (w n : ℕ), 0 < w → ∀ (f g : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) → (∀ i < n, g i < 2 ^ w) →
      word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i))
    (h_shr_and : ∀ (w n s k : ℕ), 0 < w → s + k ≤ w → ∀ (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) →
      ((word (2 ^ w) n f) >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ k - 1) =
        word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ k))
    {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 4 * n, f i < 2 ^ 20) :
    let x := word (2 ^ 96) (4 * n) f
    let m4 := word (2 ^ 384) n (fun _ => 2 ^ 24 - 1)
    (x &&& m4) + ((x >>> 96) &&& m4) + ((x >>> 192) &&& m4) + ((x >>> 288) &&& m4) =
      word (2 ^ 384) n (fun q => f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3)) := by
  intro x m4
  let B : ℕ → ℕ := fun q =>
    f (4 * q) + 2 ^ 96 * f (4 * q + 1) + 2 ^ 192 * f (4 * q + 2) + 2 ^ 288 * f (4 * q + 3)
  have hlt96 : ∀ u, u < 2 ^ 20 → u < 2 ^ 96 := fun u hu => lt_trans hu (by decide)
  have hlt192 : ∀ a b, a < 2 ^ 20 → b < 2 ^ 20 → a + 2 ^ 96 * b < 2 ^ 192 := fun a b ha hb => by
    have h1 : a + 2 ^ 96 * b < 2 ^ 96 + 2 ^ 96 * 2 ^ 20 := by
      have := hlt96 a ha
      have : 2 ^ 96 * b < 2 ^ 96 * 2 ^ 20 := Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos 96)
      omega
    have h2 : 2 ^ 96 + 2 ^ 96 * 2 ^ 20 ≤ 2 ^ 96 * 2 ^ 96 := by
      have : 1 + 2 ^ 20 ≤ 2 ^ 96 := by decide
      calc 2 ^ 96 + 2 ^ 96 * 2 ^ 20 = 2 ^ 96 * (1 + 2 ^ 20) := by ring
        _ ≤ 2 ^ 96 * 2 ^ 96 := Nat.mul_le_mul_left _ this
    have h3 : (2 : ℕ) ^ 96 * 2 ^ 96 = 2 ^ 192 := by rw [← pow_add]
    omega
  have hlt288 : ∀ a b c, a < 2 ^ 20 → b < 2 ^ 20 → c < 2 ^ 20 →
      a + 2 ^ 96 * b + 2 ^ 192 * c < 2 ^ 288 := fun a b c ha hb hc => by
    have h1 := hlt192 a b ha hb
    have h2 : 2 ^ 192 * c < 2 ^ 192 * 2 ^ 20 := Nat.mul_lt_mul_of_pos_left hc (Nat.two_pow_pos 192)
    have h3 : 2 ^ 192 + 2 ^ 192 * 2 ^ 20 ≤ 2 ^ 192 * 2 ^ 96 := by
      have : 1 + 2 ^ 20 ≤ 2 ^ 96 := by decide
      calc 2 ^ 192 + 2 ^ 192 * 2 ^ 20 = 2 ^ 192 * (1 + 2 ^ 20) := by ring
        _ ≤ 2 ^ 192 * 2 ^ 96 := Nat.mul_le_mul_left _ this
    have h4 : (2 : ℕ) ^ 192 * 2 ^ 96 = 2 ^ 288 := by rw [← pow_add]
    omega
  have hB_lt : ∀ q < n, B q < 2 ^ 384 := fun q hq => by
    dsimp only [B]
    have h1 := hlt288 (f (4 * q)) (f (4 * q + 1)) (f (4 * q + 2))
      (hf (4 * q) (by omega)) (hf (4 * q + 1) (by omega)) (hf (4 * q + 2) (by omega))
    have h2 : 2 ^ 288 * f (4 * q + 3) < 2 ^ 288 * 2 ^ 20 :=
      Nat.mul_lt_mul_of_pos_left (hf (4 * q + 3) (by omega)) (pow_pos (by decide : 0 < 2) 288)
    have h3 : 2 ^ 288 + 2 ^ 288 * 2 ^ 20 ≤ 2 ^ 288 * 2 ^ 96 := by
      have : 1 + 2 ^ 20 ≤ 2 ^ 96 := by decide
      calc 2 ^ 288 + 2 ^ 288 * 2 ^ 20 = 2 ^ 288 * (1 + 2 ^ 20) := by ring
        _ ≤ 2 ^ 288 * 2 ^ 96 := Nat.mul_le_mul_left _ this
    have h4 : (2 : ℕ) ^ 288 * 2 ^ 96 = 2 ^ 384 := by rw [← pow_add]
    exact lt_of_lt_of_le (Nat.add_lt_add h1 h2) (h3.trans h4.le)
  have hx_eq : x = word (2 ^ 384) n B := by
    dsimp only [x, B]
    have hgen : ∀ m, word (2 ^ 96) (4 * m) f =
        word (2 ^ 384) m (fun q => f (4 * q) + 2 ^ 96 * f (4 * q + 1) + 2 ^ 192 * f (4 * q + 2) + 2 ^ 288 * f (4 * q + 3)) := by
      intro m
      induction m with
      | zero => simp [word]
      | succ m ih =>
        have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
        rw [h4, word_split, ih]
        conv_rhs => unfold word; rw [Finset.sum_range_succ]
        change word (2 ^ 384) m _ + (2 ^ 96) ^ (4 * m) * word (2 ^ 96) 4 (fun j => f (4 * m + j)) =
          word (2 ^ 384) m _ + _ * (2 ^ 384) ^ m
        have hpow : (2 ^ 96 : ℕ) ^ (4 * m) = (2 ^ 384) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hw4 : word (2 ^ 96) 4 (fun j => f (4 * m + j)) =
            f (4 * m) + 2 ^ 96 * f (4 * m + 1) + 2 ^ 192 * f (4 * m + 2) + 2 ^ 288 * f (4 * m + 3) := by
          unfold word
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have p0 : (2 ^ 96 : ℕ) ^ 0 = 1 := pow_zero _
          have p1 : (2 ^ 96 : ℕ) ^ 1 = 2 ^ 96 := pow_one _
          have p2 : (2 ^ 96 : ℕ) ^ 2 = 2 ^ 192 := by rw [← pow_mul]
          have p3 : (2 ^ 96 : ℕ) ^ 3 = 2 ^ 288 := by rw [← pow_mul]
          rw [p0, p1, p2, p3, Nat.mul_one,
            mul_comm (f (4 * m + 1)), mul_comm (f (4 * m + 2)), mul_comm (f (4 * m + 3))]
          dsimp only; rw [Nat.add_zero]
        rw [hpow, hw4, mul_comm]
    exact hgen n
  have h24_96 : (2 : ℕ) ^ 96 = 2 ^ 24 * 2 ^ 72 := by rw [← pow_add]
  have h24_192 : (2 : ℕ) ^ 192 = 2 ^ 24 * 2 ^ 168 := by rw [← pow_add]
  have h24_288 : (2 : ℕ) ^ 288 = 2 ^ 24 * 2 ^ 264 := by rw [← pow_add]
  have h96_192 : (2 : ℕ) ^ 192 = 2 ^ 96 * 2 ^ 96 := by rw [← pow_add]
  have h96_288 : (2 : ℕ) ^ 288 = 2 ^ 96 * 2 ^ 192 := by rw [← pow_add]
  have h0 : x &&& m4 = word (2 ^ 384) n (fun q => f (4 * q)) := by
    rw [hx_eq]
    have hm : ∀ q < n, 2 ^ 24 - 1 < 2 ^ 384 := fun _ _ => by
      have : (2 : ℕ) ^ 24 ≤ 2 ^ 384 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
      omega
    rw [h_and 384 n (by decide) B _ hB_lt hm]
    apply word_congr; intro q hq
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hdiv : B q = f (4 * q) + 2 ^ 24 * (2 ^ 72 * f (4 * q + 1) + 2 ^ 168 * f (4 * q + 2) + 2 ^ 264 * f (4 * q + 3)) := by
      dsimp only [B]; rw [h24_96, h24_192, h24_288]; ring
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_trans (hf (4 * q) (by omega)) (by decide))]
  have h1 : (x >>> 96) &&& m4 = word (2 ^ 384) n (fun q => f (4 * q + 1)) := by
    rw [hx_eq, h_shr_and 384 n 96 24 (by decide) (by decide) B hB_lt]
    apply word_congr; intro q hq
    rw [Nat.shiftRight_eq_div_pow]
    have hdiv : B q = f (4 * q) + 2 ^ 96 * (f (4 * q + 1) + 2 ^ 96 * f (4 * q + 2) + 2 ^ 192 * f (4 * q + 3)) := by
      dsimp only [B]; rw [h96_192, h96_288]; ring
    rw [hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 96),
      Nat.div_eq_of_lt (hlt96 _ (hf (4 * q) (by omega))), Nat.zero_add]
    have hrem : f (4 * q + 1) + 2 ^ 96 * f (4 * q + 2) + 2 ^ 192 * f (4 * q + 3) =
        f (4 * q + 1) + 2 ^ 24 * (2 ^ 72 * f (4 * q + 2) + 2 ^ 168 * f (4 * q + 3)) := by
      rw [h24_96, h24_192]; ring
    rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_trans (hf (4 * q + 1) (by omega)) (by decide))]
  have h2 : (x >>> 192) &&& m4 = word (2 ^ 384) n (fun q => f (4 * q + 2)) := by
    rw [hx_eq, h_shr_and 384 n 192 24 (by decide) (by decide) B hB_lt]
    apply word_congr; intro q hq
    rw [Nat.shiftRight_eq_div_pow]
    have hlo := hlt192 (f (4 * q)) (f (4 * q + 1)) (hf (4 * q) (by omega)) (hf (4 * q + 1) (by omega))
    have hdiv : B q = (f (4 * q) + 2 ^ 96 * f (4 * q + 1)) + 2 ^ 192 * (f (4 * q + 2) + 2 ^ 96 * f (4 * q + 3)) := by
      dsimp only [B]; rw [h96_288]; ring
    rw [hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 192), Nat.div_eq_of_lt hlo, Nat.zero_add]
    have hrem : f (4 * q + 2) + 2 ^ 96 * f (4 * q + 3) = f (4 * q + 2) + 2 ^ 24 * (2 ^ 72 * f (4 * q + 3)) := by
      rw [h24_96]; ring
    rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_trans (hf (4 * q + 2) (by omega)) (by decide))]
  have h3 : (x >>> 288) &&& m4 = word (2 ^ 384) n (fun q => f (4 * q + 3)) := by
    rw [hx_eq, h_shr_and 384 n 288 24 (by decide) (by decide) B hB_lt]
    apply word_congr; intro q hq
    rw [Nat.shiftRight_eq_div_pow]
    have hlo := hlt288 (f (4 * q)) (f (4 * q + 1)) (f (4 * q + 2))
      (hf (4 * q) (by omega)) (hf (4 * q + 1) (by omega)) (hf (4 * q + 2) (by omega))
    have hdiv : B q = (f (4 * q) + 2 ^ 96 * f (4 * q + 1) + 2 ^ 192 * f (4 * q + 2)) + 2 ^ 288 * f (4 * q + 3) := rfl
    rw [hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 288), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.mod_eq_of_lt (lt_trans (hf (4 * q + 3) (by omega)) (by decide))]
  rw [h0, h1, h2, h3, word_add, word_add, word_add]

/-- Composing `D` steps of `compactStep` proves `compactLoop` packs `word (2^W) (2^D) f` into `word (2^Wout) (2^D) f`. -/
def compactMasks (compactMask : ℕ → ℕ → ℕ → ℕ → ℕ) (Wout W D : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 => compactMask Wout W D (D - (rem + 1)) :: compactMasks compactMask Wout W D rem

theorem compactLoop_spec
    (compactMask : ℕ → ℕ → ℕ → ℕ → ℕ)
    (compactLoop : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ)
    (hloop_nil : ∀ Wout W D k x, compactLoop Wout W D k [] x = x)
    (hloop_cons : ∀ Wout W D k m ms x,
      compactLoop Wout W D k (m :: ms) x =
        compactLoop Wout W D (k + 1) ms ((x &&& m) ||| (((x >>> (W * ((1 : ℕ) <<< k))) &&& m) <<< (Wout * ((1 : ℕ) <<< k)))))
    (hstep : ∀ {Wout W D k : ℕ}, 0 < Wout → Wout ≤ W → k < D → ∀ (f : ℕ → ℕ), (∀ i < 2 ^ D, f i < 2 ^ Wout) →
      let m := compactMask Wout W D k
      let x := word (2 ^ (W * 2 ^ k)) (2 ^ (D - k)) (fun j => word (2 ^ Wout) (2 ^ k) (fun u => f (2 ^ k * j + u)))
      (x &&& m) ||| (((x >>> (W * ((1 : ℕ) <<< k))) &&& m) <<< (Wout * ((1 : ℕ) <<< k))) =
        word (2 ^ (W * 2 ^ (k + 1))) (2 ^ (D - (k + 1)))
          (fun j => word (2 ^ Wout) (2 ^ (k + 1)) (fun u => f (2 ^ (k + 1) * j + u))))
    {Wout W D : ℕ} (hWout : 0 < Wout) (hW : Wout ≤ W) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ D, f i < 2 ^ Wout) :
    compactLoop Wout W D 0 (compactMasks compactMask Wout W D D) (word (2 ^ W) (2 ^ D) f) =
      word (2 ^ Wout) (2 ^ D) f := by
  have hgen : ∀ rem, rem ≤ D →
      compactLoop Wout W D (D - rem) (compactMasks compactMask Wout W D rem)
        (word (2 ^ (W * 2 ^ (D - rem))) (2 ^ rem)
          (fun j => word (2 ^ Wout) (2 ^ (D - rem)) (fun u => f (2 ^ (D - rem) * j + u)))) =
      word (2 ^ Wout) (2 ^ D) f := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [compactMasks, Nat.sub_zero, pow_zero, hloop_nil]
      simp [word]
    | succ r ih =>
      intro hr
      simp only [compactMasks, hloop_cons]
      have hk : D - (r + 1) < D := by omega
      have hsub : D - (D - (r + 1)) = r + 1 := by omega
      have hsub2 : D - (D - (r + 1) + 1) = r := by omega
      have hnext : D - (r + 1) + 1 = D - r := by omega
      have hs := hstep hWout hW hk f hf
      rw [hsub, hsub2, hnext] at hs
      rw [hs, hnext]
      exact ih (by omega)
  have h0 := hgen D le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.one_mul] at h0
  convert h0 using 2
  apply word_congr; intro j _; simp [word]

/-- Exact `(P, Q)` extraction for one 96-bit row of `R = 32768` lanes (`f i ≤ 224`). -/
theorem exactPQ96_row
    (hmodsq : ∀ {b n : ℕ}, 2 ≤ b → ∀ (f : ℕ → ℕ),
      (∑ i ∈ range n, f i) < b - 1 → (∑ i ∈ range n, i * f i) < b - 1 →
      let B := b - 1
      let r := word b n f % (B * B)
      r % B = ∑ i ∈ range n, f i ∧ r / B = ∑ i ∈ range n, i * f i)
    (f : ℕ → ℕ) (hf : ∀ t < R, f t ≤ 1536) :
    let b96 := 2 ^ 96 - 1
    let r := word (2 ^ 96) R f % (b96 * b96)
    r % b96 = ∑ t ∈ range R, f t ∧ r / b96 = ∑ t ∈ range R, t * f t := by
  apply hmodsq (b := 2 ^ 96) (by decide) f
  · have h1 : ∑ t ∈ range R, f t ≤ ∑ _t ∈ range R, 1536 :=
      Finset.sum_le_sum (fun t ht => hf t (Finset.mem_range.mp ht))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have h2 : R * 1536 < 2 ^ 96 - 1 := by decide
    exact lt_of_le_of_lt h1 h2
  · have h1 : ∑ t ∈ range R, t * f t ≤ ∑ _t ∈ range R, (R * 1536) :=
      Finset.sum_le_sum (fun t ht => by
        have htR : t < R := Finset.mem_range.mp ht
        have hft := hf t htR
        exact Nat.mul_le_mul htR.le hft)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have h2 : R * (R * 1536) < 2 ^ 96 - 1 := by decide
    exact lt_of_le_of_lt h1 h2

/-- Multi-slice `live56` loop over 96-bit lanes (`k` slices cover widths up to `48 * k`). -/
def sieveSlicesLoop
    (min96 : ℕ → ℕ → ℕ) (live48Slice : ℕ → ℕ → ℕ) (val48 add48 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, lo, w, acc =>
      let w0 := min96 w val48
      let cnt := live48Slice lo w0
      sieveSlicesLoop min96 live48Slice val48 add48 k (lo + add48) (w - w0) (acc + cnt)

theorem sieveSlicesLoop_spec
    {n : ℕ}
    {min96 : ℕ → ℕ → ℕ} {live48Slice : ℕ → ℕ → ℕ}
    (hmin : ∀ (f g : ℕ → ℕ), (∀ i < n, f i < 2 ^ 95) → (∀ i < n, g i < 2 ^ 95) →
      min96 (word (2 ^ 96) n f) (word (2 ^ 96) n g) = word (2 ^ 96) n (fun i => min (f i) (g i)))
    (hlive : ∀ (lo w : ℕ → ℕ), (∀ i < n, lo i < 18000000000) → (∀ i < n, w i ≤ 48) →
      live48Slice (word (2 ^ 96) n lo) (word (2 ^ 96) n w) =
        word (2 ^ 96) n (fun i => ((Ico (lo i) (lo i + w i)).filter (fun m => m.Coprime wheel)).card))
    (hcard_add : ∀ (lo w1 w2 : ℕ),
      ((Ico lo (lo + (w1 + w2))).filter (fun m => m.Coprime wheel)).card =
      ((Ico lo (lo + w1)).filter (fun m => m.Coprime wheel)).card +
      ((Ico (lo + w1) (lo + w1 + w2)).filter (fun m => m.Coprime wheel)).card) :
    ∀ (k : ℕ) (lo w acc : ℕ → ℕ),
      (∀ i < n, lo i + 48 * k < 18000000000) →
      (∀ i < n, w i ≤ 48 * k) →
      sieveSlicesLoop min96 live48Slice
          (word (2 ^ 96) n (fun _ => 48)) (word (2 ^ 96) n (fun _ => 48))
          k (word (2 ^ 96) n lo) (word (2 ^ 96) n w) (word (2 ^ 96) n acc) =
        word (2 ^ 96) n (fun i => acc i + ((Ico (lo i) (lo i + w i)).filter (fun m => m.Coprime wheel)).card) := by
  intro k
  induction k with
  | zero =>
    intro lo w acc _ hw
    simp only [sieveSlicesLoop]
    apply word_congr; intro i hi
    have hw0 : w i = 0 := by have := hw i hi; omega
    simp [hw0]
  | succ k ih =>
    intro lo w acc hlo hw
    simp only [sieveSlicesLoop]
    have hw95 : ∀ i < n, w i < 2 ^ 95 := fun i hi => by
      have := hlo i hi; have := hw i hi; omega
    have h48_95 : ∀ i < n, (48 : ℕ) < 2 ^ 95 := fun _ _ => by decide
    have hlo_bd : ∀ i < n, lo i < 18000000000 := fun i hi => by have := hlo i hi; omega
    rw [hmin w (fun _ => 48) hw95 h48_95,
      hlive lo (fun i => min (w i) 48) hlo_bd (fun _ _ => min_le_right _ _),
      word_add, word_sub _ _ _ _ (fun _ _ => min_le_left _ _), word_add]
    have hrec := ih (fun i => lo i + 48) (fun i => w i - min (w i) 48)
      (fun i => acc i + ((Ico (lo i) (lo i + min (w i) 48)).filter (fun m => m.Coprime wheel)).card)
      (fun i hi => by have := hlo i hi; omega)
      (fun i hi => by have := hw i hi; omega)
    rw [hrec]
    apply word_congr; intro i hi
    by_cases hle : w i ≤ 48
    · have hmin_eq : min (w i) 48 = w i := min_eq_left hle
      simp [hmin_eq]
    · have hmin_eq : min (w i) 48 = 48 := min_eq_right (by omega)
      have hadd_w : 48 + (w i - 48) = w i := by omega
      rw [hmin_eq, Nat.add_assoc, ← hcard_add (lo i) 48 (w i - 48), hadd_w]

/-- Structural-fuel binary-tree range sieve parameterized by `(wf, wc, rowLen, coarseLen)` to prevent kernel constant unfolding. -/
def sieveRangeFuel (wf wc rowLen coarseLen : ℕ) (rowFn : ℕ → Bool → Bool × ℕ × ℕ × ℕ × ℕ) (wantCoarse : Bool) :
    ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | _, _, 0 => (true, 0, 0, 0, 0)
  | _, startRow, 1 => rowFn startRow wantCoarse
  | 0, _, _ => (false, 0, 0, 0, 0)
  | fuel + 1, startRow, n + 2 =>
      let half := (n + 2) / 2
      let (ok1, f1, c1, p1, q1) := sieveRangeFuel wf wc rowLen coarseLen rowFn wantCoarse fuel startRow half
      if ok1 then
        let (ok2, f2, c2, p2, q2) := sieveRangeFuel wf wc rowLen coarseLen rowFn wantCoarse fuel (startRow + half) (n + 2 - half)
        if ok2 then
          let fine := f1 + (f2 <<< (wf * rowLen * half))
          let coarse := if wantCoarse then c1 + (c2 <<< (wc * coarseLen * half)) else 0
          (true, fine, coarse, p1 + p2, q1 + q2 + (half * rowLen) * p2)
        else (false, 0, 0, 0, 0)
      else (false, 0, 0, 0, 0)

theorem sieveRangeFuel_spec
    (wf wc rowLen coarseLen : ℕ)
    {rowFn : ℕ → Bool → Bool × ℕ × ℕ × ℕ × ℕ}
    {fineCnt coarseCnt : ℕ → ℕ}
    (hrow : ∀ k wantCoarse fRow cRow pRow qRow,
      rowFn k wantCoarse = (true, fRow, cRow, pRow, qRow) →
      fRow = word (2 ^ wf) rowLen (fun t => fineCnt (k * rowLen + t)) ∧
      (wantCoarse = true → cRow = word (2 ^ wc) coarseLen (fun q => coarseCnt (k * coarseLen + q))) ∧
      pRow = ∑ t ∈ range rowLen, fineCnt (k * rowLen + t) ∧
      qRow = ∑ t ∈ range rowLen, t * fineCnt (k * rowLen + t))
    (wantCoarse : Bool) :
    ∀ (fuel startRow n fOut cOut pOut qOut : ℕ),
      sieveRangeFuel wf wc rowLen coarseLen rowFn wantCoarse fuel startRow n = (true, fOut, cOut, pOut, qOut) →
      fOut = word (2 ^ wf) (n * rowLen) (fun i => fineCnt (startRow * rowLen + i)) ∧
      (wantCoarse = true → cOut = word (2 ^ wc) (n * coarseLen) (fun i => coarseCnt (startRow * coarseLen + i))) ∧
      pOut = ∑ i ∈ range (n * rowLen), fineCnt (startRow * rowLen + i) ∧
      qOut = ∑ i ∈ range (n * rowLen), i * fineCnt (startRow * rowLen + i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro startRow n fOut cOut pOut qOut hok
    match n with
    | 0 =>
      simp only [sieveRangeFuel, Prod.mk.injEq, true_and] at hok
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
      simp [word]
    | 1 =>
      simp only [sieveRangeFuel] at hok
      simpa [Nat.one_mul] using hrow startRow wantCoarse fOut cOut pOut qOut hok
    | m + 2 => simp [sieveRangeFuel] at hok
  | succ fuel ih =>
    intro startRow n fOut cOut pOut qOut hok
    match n with
    | 0 =>
      simp only [sieveRangeFuel, Prod.mk.injEq, true_and] at hok
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
      simp [word]
    | 1 =>
      simp only [sieveRangeFuel] at hok
      simpa [Nat.one_mul] using hrow startRow wantCoarse fOut cOut pOut qOut hok
    | m + 2 =>
      let half := (m + 2) / 2
      simp only [sieveRangeFuel] at hok
      cases h1 : sieveRangeFuel wf wc rowLen coarseLen rowFn wantCoarse fuel startRow half with
      | mk ok1 r1 =>
        cases r1 with | mk f1 r1 =>
        cases r1 with | mk c1 r1 =>
        cases r1 with | mk p1 q1 =>
        rw [h1] at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          cases h2 : sieveRangeFuel wf wc rowLen coarseLen rowFn wantCoarse fuel (startRow + half) (m + 2 - half) with
          | mk ok2 r2 =>
            cases r2 with | mk f2 r2 =>
            cases r2 with | mk c2 r2 =>
            cases r2 with | mk p2 q2 =>
            rw [h2] at hok
            cases ok2 with
            | false => simp at hok
            | true =>
              simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
              have hr1 := ih startRow half f1 c1 p1 q1 h1
              have hr2 := ih (startRow + half) (m + 2 - half) f2 c2 p2 q2 h2
              have hlenR : (m + 2) * rowLen = half * rowLen + (m + 2 - half) * rowLen := by
                rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
              have hlenC : (m + 2) * coarseLen = half * coarseLen + (m + 2 - half) * coarseLen := by
                rw [← Nat.add_mul]; congr 1; dsimp [half]; omega
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hr1.1, hr2.1, Nat.shiftLeft_eq, hlenR, word_split]
                have hpow : 2 ^ (wf * rowLen * half) = (2 ^ wf) ^ (half * rowLen) := by
                  rw [← pow_mul]; congr 1; ring
                rw [hpow, mul_comm _ ((2 ^ wf) ^ (half * rowLen))]
                congr 2; apply word_congr; intro j _; congr 1; ring
              · intro hw
                simp only [hw, ↓reduceIte]
                rw [hr1.2.1 hw, hr2.2.1 hw, Nat.shiftLeft_eq, hlenC, word_split]
                have hpow : 2 ^ (wc * coarseLen * half) = (2 ^ wc) ^ (half * coarseLen) := by
                  rw [← pow_mul]; congr 1; ring
                rw [hpow, mul_comm _ ((2 ^ wc) ^ (half * coarseLen))]
                congr 2; apply word_congr; intro j _; congr 1; ring
              · rw [hr1.2.2.1, hr2.2.2.1, hlenR, Finset.sum_range_add]
                congr 1; apply Finset.sum_congr rfl; intro j _; congr 1; ring
              · rw [hr1.2.2.2, hr2.2.2.2, hr2.2.2.1, hlenR, Finset.sum_range_add]
                have h2eq : ∑ j ∈ range ((m + 2 - half) * rowLen), (half * rowLen + j) * fineCnt (startRow * rowLen + (half * rowLen + j)) =
                    (∑ j ∈ range ((m + 2 - half) * rowLen), j * fineCnt ((startRow + half) * rowLen + j)) +
                    half * rowLen * ∑ j ∈ range ((m + 2 - half) * rowLen), fineCnt ((startRow + half) * rowLen + j) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro j _
                  have hidx : startRow * rowLen + (half * rowLen + j) = (startRow + half) * rowLen + j := by ring
                  rw [hidx]; ring
                rw [h2eq]; ring

/-- Coarse `s = 4` `binGood` follows immediately from fine `s = 1` `binGood` via `cbin n = bin n / 4`. -/
theorem coarse_log_bounds {bin : ℕ → ℕ} {n : ℕ}
    (hfine : (((off + bin n : ℕ) : ℝ) - (1 / 280 : ℝ)) / (M : ℝ) ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ ((off + bin n + 1 : ℕ) : ℝ) / (M : ℝ)) :
    (((off + 4 * (bin n / 4) : ℕ) : ℝ) - (1 / 280 : ℝ)) / (M : ℝ) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ ((off + 4 * (bin n / 4) + 4 : ℕ) : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hlo : 4 * (bin n / 4) ≤ bin n := Nat.mul_div_le (bin n) 4
  have hhi : bin n + 1 ≤ 4 * (bin n / 4) + 4 := by omega
  have hloR : ((off + 4 * (bin n / 4) : ℕ) : ℝ) ≤ ((off + bin n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : off + 4 * (bin n / 4) ≤ off + bin n)
  have hhiR : ((off + bin n + 1 : ℕ) : ℝ) ≤ ((off + 4 * (bin n / 4) + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : off + bin n + 1 ≤ off + 4 * (bin n / 4) + 4)
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (by linarith) hMpos.le) hfine.1
  · exact le_trans hfine.2 (div_le_div_of_nonneg_right hhiR hMpos.le)

/-- Every `n` with `1 < n ≤ 52` has a prime factor `≤ 37`, so `n.Coprime wheel → n = 1 ∨ 53 ≤ n`. -/
theorem coprime_wheel_ge53 {n : ℕ} (h1 : 1 < n) (hc : n.Coprime wheel) : 53 ≤ n := by
  by_contra hlt
  have hle : n ≤ 52 := by omega
  have hbad : ∀ k ≤ 52, 1 < k → ¬ k.Coprime wheel := by decide
  exact hbad n hle h1 hc

/-- Exact relation `wheelCount wheel B0 = 1 + ∑ i ∈ range len0, count1 i` (parameterized to avoid unfolding `2^30`). -/
theorem wheelCount_B_eq (B0 len0 : ℕ) (h1B : 1 ≤ B0) (bin : ℕ → ℕ)
    (hbin_lt : ∀ n, 53 ≤ n → n ≤ B0 → bin n < len0) :
    ((Icc 1 B0).filter (fun n => n.Coprime wheel)).card =
      1 + ∑ i ∈ range len0, ((Icc 53 B0).filter (fun n => n.Coprime wheel ∧ bin n = i)).card := by
  have hsplit : (Icc 1 B0).filter (fun n => n.Coprime wheel) =
      insert 1 ((Icc 53 B0).filter (fun n => n.Coprime wheel)) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨h1, hB⟩, hc⟩
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr ⟨⟨coprime_wheel_ge53 (by omega) hc, hB⟩, hc⟩
    · rintro (rfl | ⟨⟨h53, hB⟩, hc⟩)
      · exact ⟨⟨le_rfl, h1B⟩, Nat.coprime_one_left _⟩
      · exact ⟨⟨by omega, hB⟩, hc⟩
  have h1not : 1 ∉ (Icc 53 B0).filter (fun n => n.Coprime wheel) := by simp
  rw [hsplit, Finset.card_insert_of_notMem h1not, Nat.add_comm]
  congr 1
  have hmaps : ∀ n ∈ (Icc 53 B0).filter (fun n => n.Coprime wheel), bin n ∈ range len0 := fun n hn => by
    obtain ⟨hIcc, _⟩ := mem_filter.mp hn
    exact mem_range.mpr (hbin_lt n (mem_Icc.mp hIcc).1 (mem_Icc.mp hIcc).2)
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_eq_sum_ones]
  congr 1; ext n; simp only [mem_filter]; tauto

end M847f.Stage1

end

-- ==================== m7e_stage2_glue.lean ====================

/-!
Stage 2 pipeline glue (`M847f.Stage2`):
- `word_mul_mod_low` & `word_mul_split_exact` (exact low/high `L`-bin extraction from `Nat.mul` using `checkBands`),
- `mulChunksSym` (11 muls for `h2[0..5]`, 6 muls for `h4[0..3]`),
- `mulChunksAsym` (15 muls for `h3[0..4]`, 6 muls for `h5[0..2]`),
- `mulCoarseTrunc` (6 coarse muls for `ch2, ch3, ch6` at `77*LP`, `ch7` at `40*LP`, `ch4_low, ch8` at `3*LP`),
- Exact `BinTransfer.count` convolution identity (`count_add_eq_conv`),
- Exact `(P_init, Q_init)` accumulation across full chunks + initial slice of active chunk.
-/

noncomputable section

namespace M847f.Stage2
open M847f.Const

open Finset

def fineLim : ℕ := 1864135 -- 9 * 1864135 = 16777215 < 2^24


theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp only [word, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

theorem conv_comm (f g : ℕ → ℕ) (i : ℕ) : conv f g i = conv g f i := by
  unfold conv
  refine Finset.sum_bij (fun v _ => (v.2, v.1)) ?_ ?_ ?_ ?_
  · intro v hv; exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hv; omega)
  · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro v hv; exact ⟨(v.2, v.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hv; omega), rfl⟩
  · intro v _; exact Nat.mul_comm _ _

/-- Exact low-half extraction `(word (2^24) N f * word (2^24) N g) % 2^(24*N)` requiring overflow freedom ONLY on `< N`! -/
theorem word_mul_mod_low
    (hmul : ∀ (b n m : ℕ) (f g : ℕ → ℕ),
      word b n f * word b m g =
        word b (n + m) (fun k => conv (fun i => if i < n then f i else 0) (fun j => if j < m then g j else 0) k))
    {N : ℕ} (f g : ℕ → ℕ)
    (hbd : ∀ k < N, conv (fun i => if i < N then f i else 0) (fun j => if j < N then g j else 0) k < 2 ^ 24) :
    (word (2 ^ 24) N f * word (2 ^ 24) N g) % ((1 : ℕ) <<< (24 * N)) =
      word (2 ^ 24) N (conv f g) := by
  let f' := fun i => if i < N then f i else 0
  let g' := fun j => if j < N then g j else 0
  rw [hmul (2 ^ 24) N N f g, word_split, Nat.one_shiftLeft, pow_mul]
  have hlo : word (2 ^ 24) N (conv f' g') < (2 ^ 24) ^ N := word_bound _ _ _ hbd
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  apply word_congr; intro k hk
  unfold conv; apply Finset.sum_congr rfl; intro v hv
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  simp [f', g', show v.1 < N by omega, show v.2 < N by omega]

/-- Exact low+high split of `word (2^24) N f * word (2^24) N g` requiring overflow freedom on `< 2 * N`. -/
theorem word_mul_split_exact
    (hmul : ∀ (b n m : ℕ) (f g : ℕ → ℕ),
      word b n f * word b m g =
        word b (n + m) (fun k => conv (fun i => if i < n then f i else 0) (fun j => if j < m then g j else 0) k))
    {N : ℕ} (f g : ℕ → ℕ)
    (hbd : ∀ k < 2 * N, conv (fun i => if i < N then f i else 0) (fun j => if j < N then g j else 0) k < 2 ^ 24) :
    let prod := word (2 ^ 24) N f * word (2 ^ 24) N g
    let f' := fun i => if i < N then f i else 0
    let g' := fun j => if j < N then g j else 0
    prod % ((1 : ℕ) <<< (24 * N)) = word (2 ^ 24) N (fun r => conv f' g' r) ∧
    prod >>> (24 * N) = word (2 ^ 24) N (fun r => conv f' g' (N + r)) := by
  intro prod f' g'
  dsimp only [prod]
  rw [hmul (2 ^ 24) N N f g, word_split, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, pow_mul]
  have hlo : word (2 ^ 24) N (conv f' g') < (2 ^ 24) ^ N :=
    word_bound _ _ _ (fun k hk => hbd k (by omega))
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Polynomial power coefficient convolution: `(P ^ (a + b)).coeff k = conv (P ^ a).coeff (P ^ b).coeff k`. -/
theorem poly_pow_coeff_add (P : Polynomial ℕ) (a b k : ℕ) :
    (P ^ (a + b)).coeff k = conv (fun i => (P ^ a).coeff i) (fun j => (P ^ b).coeff j) k := by
  rw [pow_add, Polynomial.coeff_mul]
  rfl

/-- Exact single chunk convolution decomposition for arbitrary `cMax` (only needs chunks `0..cMax`, no high-half assumption on `a+b = cMax`!). -/
theorem chunk_conv_decomp {L0 : ℕ} (hL0 : 0 < L0) (f g : ℕ → ℕ) (c r : ℕ) (hr : r < L0) :
    let hsub (a b k : ℕ) : ℕ :=
      conv (fun i => if i < L0 then f (L0 * a + i) else 0)
           (fun j => if j < L0 then g (L0 * b + j) else 0) k
    conv f g (L0 * c + r) =
      (∑ a ∈ range (c + 1), hsub a (c - a) r) +
      (if c = 0 then 0 else ∑ a ∈ range c, hsub a (c - 1 - a) (L0 + r)) := by
  intro hsub
  let i := L0 * c + r
  have hi_eq : i = L0 * c + r := rfl
  let B0 := (range (c + 1)).image (fun a => (a, c - a))
  let B1 := if c = 0 then (∅ : Finset (ℕ × ℕ)) else (range c).image (fun a => (a, c - 1 - a))
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro pq h0 h1
    by_cases hc : c = 0
    · simp [B1, hc] at h1
    · simp only [B0, B1, hc, ↓reduceIte, mem_image, mem_range] at h0 h1
      obtain ⟨a0, ha0, rfl⟩ := h0
      obtain ⟨a1, ha1, h1eq⟩ := h1
      have h1a := congrArg Prod.fst h1eq
      have h1b := congrArg Prod.snd h1eq
      omega
  have hfib (pq : ℕ × ℕ) (k : ℕ) (hk : L0 * (pq.1 + pq.2) + k = i) :
      hsub pq.1 pq.2 k = ∑ v ∈ (antidiagonal i).filter (fun v => (v.1 / L0, v.2 / L0) = pq), f v.1 * g v.2 := by
    unfold hsub conv
    have hfilt : (∑ v ∈ antidiagonal k,
          (if v.1 < L0 then f (L0 * pq.1 + v.1) else 0) * (if v.2 < L0 then g (L0 * pq.2 + v.2) else 0)) =
        ∑ v ∈ (antidiagonal k).filter (fun v => v.1 < L0 ∧ v.2 < L0), f (L0 * pq.1 + v.1) * g (L0 * pq.2 + v.2) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _
      by_cases h1 : v.1 < L0 <;> by_cases h2 : v.2 < L0 <;> simp [h1, h2]
    rw [hfilt]
    refine Finset.sum_bij (fun v _ => (L0 * pq.1 + v.1, L0 * pq.2 + v.2)) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvk, hv1, hv2⟩ := mem_filter.mp hv
      have hvs := Finset.HasAntidiagonal.mem_antidiagonal.mp hvk
      refine mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by nlinarith), Prod.ext ?_ ?_⟩
      · dsimp only; rw [Nat.mul_add_div hL0, Nat.div_eq_of_lt hv1, Nat.add_zero]
      · dsimp only; rw [Nat.mul_add_div hL0, Nat.div_eq_of_lt hv2, Nat.add_zero]
    · intro u _ v _ huv
      exact Prod.ext (by have := congrArg Prod.fst huv; omega) (by have := congrArg Prod.snd huv; omega)
    · intro u hu
      obtain ⟨hui, hupq⟩ := mem_filter.mp hu
      have hus := Finset.HasAntidiagonal.mem_antidiagonal.mp hui
      have hu1 : u.1 / L0 = pq.1 := congrArg Prod.fst hupq
      have hu2 : u.2 / L0 = pq.2 := congrArg Prod.snd hupq
      have hd1 := Nat.div_add_mod u.1 L0
      have hd2 := Nat.div_add_mod u.2 L0
      refine ⟨(u.1 % L0, u.2 % L0), mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by nlinarith),
        Nat.mod_lt _ hL0, Nat.mod_lt _ hL0⟩, Prod.ext (by rw [← hu1]; exact hd1) (by rw [← hu2]; exact hd2)⟩
    · intro _ _; rfl
  have hmaps : ∀ v ∈ antidiagonal i, (v.1 / L0, v.2 / L0) ∈ B0 ∪ B1 := by
    intro v hv
    have hvs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    have hd1 := Nat.div_add_mod v.1 L0
    have hd2 := Nat.div_add_mod v.2 L0
    have hm1 : v.1 % L0 < L0 := Nat.mod_lt _ hL0
    have hm2 : v.2 % L0 < L0 := Nat.mod_lt _ hL0
    have hsum : L0 * (v.1 / L0 + v.2 / L0) + (v.1 % L0 + v.2 % L0) = L0 * c + r := by linarith
    have hmul_inj : ∀ {a b c' d : ℕ}, b < L0 → d < L0 → L0 * a + b = L0 * c' + d → a = c' := by
      intro a b c' d hb' hd' heq'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : L0 * (a + 1) ≤ L0 * c' := Nat.mul_le_mul_left L0 (by omega)
        rw [Nat.mul_succ] at this; omega
      · have : L0 * (c' + 1) ≤ L0 * a := Nat.mul_le_mul_left L0 (by omega)
        rw [Nat.mul_succ] at this; omega
    by_cases hcar : L0 ≤ v.1 % L0 + v.2 % L0
    · have hsum1 : L0 * (v.1 / L0 + v.2 / L0 + 1) + (v.1 % L0 + v.2 % L0 - L0) = L0 * c + r := by
        rw [Nat.mul_succ]
        have hsub' : L0 + (v.1 % L0 + v.2 % L0 - L0) = v.1 % L0 + v.2 % L0 := by omega
        linarith
      have heq : v.1 / L0 + v.2 / L0 + 1 = c := hmul_inj (by omega) hr hsum1
      have hcnz : c ≠ 0 := by rw [← heq]; exact Nat.succ_ne_zero _
      apply mem_union_right
      simp only [B1, hcnz, ↓reduceIte, mem_image, mem_range]
      exact ⟨v.1 / L0, by generalize v.1 / L0 = a at heq ⊢; generalize v.2 / L0 = b at heq ⊢; omega,
        Prod.ext rfl (by generalize v.1 / L0 = a at heq ⊢; generalize v.2 / L0 = b at heq ⊢; omega)⟩
    · have heq : v.1 / L0 + v.2 / L0 = c := hmul_inj (by omega) hr hsum
      apply mem_union_left
      simp only [B0, mem_image, mem_range]
      exact ⟨v.1 / L0, by generalize v.1 / L0 = a at heq ⊢; generalize v.2 / L0 = b at heq ⊢; omega,
        Prod.ext rfl (by generalize v.1 / L0 = a at heq ⊢; generalize v.2 / L0 = b at heq ⊢; omega)⟩
  have hS0 : (∑ a ∈ range (c + 1), hsub a (c - a) r) =
      ∑ pq ∈ B0, ∑ v ∈ (antidiagonal i).filter (fun v => (v.1 / L0, v.2 / L0) = pq), f v.1 * g v.2 := by
    rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    apply Finset.sum_congr rfl; intro a ha
    have ha' : a < c + 1 := mem_range.mp ha
    exact hfib (a, c - a) r (by rw [show a + (c - a) = c by omega])
  have hS1 : (if c = 0 then 0 else ∑ a ∈ range c, hsub a (c - 1 - a) (L0 + r)) =
      ∑ pq ∈ B1, ∑ v ∈ (antidiagonal i).filter (fun v => (v.1 / L0, v.2 / L0) = pq), f v.1 * g v.2 := by
    by_cases hc : c = 0
    · simp [B1, hc]
    · simp only [B1, hc, ↓reduceIte]
      rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      apply Finset.sum_congr rfl; intro a ha
      have ha' : a < c := mem_range.mp ha
      exact hfib (a, c - 1 - a) (L0 + r) (by
        have h1 : a + (c - 1 - a) = c - 1 := by omega
        have h2 : L0 * (c - 1) + L0 = L0 * c := by
          cases c with | zero => contradiction | succ c' => simp [Nat.mul_succ]
        dsimp only; rw [h1]; linarith)
  rw [hS0, hS1, ← Finset.sum_union hdisj, Finset.sum_fiberwise_of_maps_to hmaps]
  rfl

/-- Symmetry helper for `f = g`: pairs `(a, b)` with `a < b` count twice, `(a, a)` counts once! -/
theorem sym_sum_2 {n : ℕ} (F : ℕ → ℕ → ℕ) (hsym : ∀ a b, F a b = F b a) :
    (∑ a ∈ range (n + 1), F a (n - a)) =
      (∑ a ∈ range ((n + 1) / 2), 2 * F a (n - a)) + (if n % 2 = 0 then F (n / 2) (n / 2) else 0) := by
  let half := (n + 1) / 2
  have hsplit1 : n + 1 = half + (n + 1 - half) := by dsimp [half]; omega
  conv_lhs => rw [hsplit1, Finset.sum_range_add]
  by_cases hev : n % 2 = 0
  · have hhalf : half = n / 2 := by dsimp [half]; omega
    have hrem : n + 1 - half = 1 + half := by dsimp [half]; omega
    rw [hrem, Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]
    have hmid : F (half + 0) (n - (half + 0)) = F (n / 2) (n / 2) := by
      rw [Nat.add_zero, hhalf, show n - n / 2 = n / 2 by omega]
    have hmirror : ∑ x ∈ range half, F (half + (1 + x)) (n - (half + (1 + x))) =
        ∑ a ∈ range half, F a (n - a) := by
      refine Finset.sum_bij (fun x _ => half - 1 - x) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_range] at hx ⊢; omega
      · intro a ha b hb h; simp only [mem_range] at ha hb; omega
      · intro a ha; simp only [mem_range] at ha
        exact ⟨half - 1 - a, mem_range.mpr (by omega), by omega⟩
      · intro x hx; simp only [mem_range] at hx
        rw [hsym]
        congr 1 <;> omega
    rw [hmid, hmirror, ite_eq_left hev]
    have h2 : ∑ a ∈ range half, (F a (n - a) + F a (n - a)) = ∑ a ∈ range half, 2 * F a (n - a) :=
      Finset.sum_congr rfl (fun a _ => by ring)
    change ∑ x ∈ range half, F x (n - x) + (F (n / 2) (n / 2) + ∑ a ∈ range half, F a (n - a)) =
      ∑ a ∈ range half, 2 * F a (n - a) + F (n / 2) (n / 2)
    rw [← h2, Finset.sum_add_distrib]
    ring
  · have hrem : n + 1 - half = half := by dsimp [half]; omega
    rw [hrem, ite_eq_right hev, Nat.add_zero]
    have hmirror : ∑ x ∈ range half, F (half + x) (n - (half + x)) = ∑ a ∈ range half, F a (n - a) := by
      refine Finset.sum_bij (fun x _ => half - 1 - x) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_range] at hx ⊢; omega
      · intro a ha b hb h; simp only [mem_range] at ha hb; omega
      · intro a ha; simp only [mem_range] at ha
        exact ⟨half - 1 - a, mem_range.mpr (by omega), by omega⟩
      · intro x hx; simp only [mem_range] at hx
        rw [hsym]; congr 1 <;> omega
    rw [hmirror, ← Finset.sum_add_distrib]
    change ∑ x ∈ range half, (F x (n - x) + F x (n - x)) = ∑ a ∈ range half, 2 * F a (n - a)
    apply Finset.sum_congr rfl; intro a _; ring

/-- Helper: `(P, Q)` shift-combine over consecutive `L`-bin chunks `0..c-1` plus a leading slice of chunk `c`. -/
theorem pq_shift_combine (f : ℕ → ℕ) (a b : ℕ) :
    (∑ i ∈ range (a + b), f i) = (∑ i ∈ range a, f i) + (∑ j ∈ range b, f (a + j)) ∧
    (∑ i ∈ range (a + b), i * f i) =
      (∑ i ∈ range a, i * f i) + (∑ j ∈ range b, j * f (a + j)) + a * (∑ j ∈ range b, f (a + j)) := by
  constructor
  · exact Finset.sum_range_add f a b
  · rw [Finset.sum_range_add]
    have hr : ∑ j ∈ range b, (a + j) * f (a + j) =
        (∑ j ∈ range b, j * f (a + j)) + a * (∑ j ∈ range b, f (a + j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hr]; ring


/-- Exact `(P, Q)` of a full convolution of two `L0`-supported functions (used to skip 34 full-chunk muls in `f3` and `f5`!). -/
theorem pq_conv_full (L0 : ℕ) (f g : ℕ → ℕ) :
    let f' := fun i => if i < L0 then f i else 0
    let g' := fun j => if j < L0 then g j else 0
    (∑ k ∈ range (2 * L0), conv f' g' k) = (∑ i ∈ range L0, f i) * (∑ j ∈ range L0, g j) ∧
    (∑ k ∈ range (2 * L0), k * conv f' g' k) =
      (∑ i ∈ range L0, i * f i) * (∑ j ∈ range L0, g j) +
      (∑ i ∈ range L0, f i) * (∑ j ∈ range L0, j * g j) := by
  intro f' g'
  have hconv_sum (w : ℕ → ℕ) :
      ∑ k ∈ range (2 * L0), w k * conv f' g' k =
        ∑ p ∈ range L0 ×ˢ range L0, w (p.1 + p.2) * (f p.1 * g p.2) := by
    have h1 : ∑ k ∈ range (2 * L0), w k * conv f' g' k =
        ∑ p ∈ (range (2 * L0)).sigma (fun k => antidiagonal k), w p.1 * (f' p.2.1 * g' p.2.2) := by
      trans (∑ k ∈ range (2 * L0), ∑ v ∈ antidiagonal k, w k * (f' v.1 * g' v.2))
      · apply Finset.sum_congr rfl; intro k _
        unfold conv; rw [Finset.mul_sum]
      · exact Finset.sum_sigma' (range (2 * L0)) (fun k => antidiagonal k)
          (fun k v => w k * (f' v.1 * g' v.2))
    rw [h1]
    have hfilt : ∑ p ∈ (range (2 * L0)).sigma (fun k => antidiagonal k), w p.1 * (f' p.2.1 * g' p.2.2) =
        ∑ p ∈ ((range (2 * L0)).sigma (fun k => antidiagonal k)).filter (fun p => p.2.1 < L0 ∧ p.2.2 < L0),
          w p.1 * (f p.2.1 * g p.2.2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p _
      by_cases h1' : p.2.1 < L0 <;> by_cases h2' : p.2.2 < L0 <;> simp [f', g', h1', h2']
    rw [hfilt]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp ⊢
      exact hp.2
    · intro a ha b hb h
      simp only [mem_filter, mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
      have h1' : a.1 = b.1 := by
        have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega
      exact Sigma.ext h1' (heq_of_eq h)
    · intro q hq
      simp only [mem_product, mem_range] at hq
      refine ⟨⟨q.1 + q.2, q⟩, ?_, rfl⟩
      simp only [mem_filter, mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨⟨by omega, trivial⟩, hq⟩
    · intro p hp
      simp only [mem_filter, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hp.1.2]
  constructor
  · have h := hconv_sum (fun _ => 1)
    simp only [one_mul] at h
    rw [h, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  · have h := hconv_sum id
    dsimp only [id] at h
    rw [h, Finset.sum_product]
    have hsplit : ∀ i ∈ range L0,
        ∑ j ∈ range L0, (i + j) * (f i * g j) =
          (i * f i) * (∑ j ∈ range L0, g j) + f i * (∑ j ∈ range L0, j * g j) := fun i _ => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

/-- Exact `(P, Q)` of `conv f g` on `[0, cut * L0)` as scalar pairs `a + b + 2 <= cut` PLUS the boundary `a + b = cut - 1` low half! -/
theorem pq_conv_prefix_chunks {L0 : ℕ} (hL0 : 0 < L0) (f g : ℕ → ℕ) (cut : ℕ) (hcut : 1 ≤ cut) :
    let sub (a b k : ℕ) : ℕ :=
      conv (fun i => if i < L0 then f (L0 * a + i) else 0)
           (fun j => if j < L0 then g (L0 * b + j) else 0) k
    let P_f (a : ℕ) := ∑ i ∈ range L0, f (L0 * a + i)
    let Q_f (a : ℕ) := ∑ i ∈ range L0, i * f (L0 * a + i)
    let P_g (b : ℕ) := ∑ j ∈ range L0, g (L0 * b + j)
    let Q_g (b : ℕ) := ∑ j ∈ range L0, j * g (L0 * b + j)
    let P_bd := ∑ r ∈ range L0, ∑ a ∈ range cut, sub a (cut - 1 - a) r
    let Q_bd := ∑ r ∈ range L0, r * ∑ a ∈ range cut, sub a (cut - 1 - a) r
    (∑ i ∈ range (cut * L0), conv f g i) =
      (∑ d ∈ range (cut - 1), ∑ a ∈ range (d + 1), P_f a * P_g (d - a)) + P_bd ∧
    (∑ i ∈ range (cut * L0), i * conv f g i) =
      (∑ d ∈ range (cut - 1), ∑ a ∈ range (d + 1),
        (Q_f a * P_g (d - a) + P_f a * Q_g (d - a) + (d * L0) * (P_f a * P_g (d - a)))) +
      (Q_bd + ((cut - 1) * L0) * P_bd) := by
  intro sub P_f Q_f P_g Q_g P_bd Q_bd
  have hdecomp : ∀ (W : ℕ → ℕ),
      ∑ i ∈ range (cut * L0), W i * conv f g i =
        (∑ c ∈ range cut, ∑ r ∈ range L0, W (L0 * c + r) * ∑ a ∈ range (c + 1), sub a (c - a) r) +
        (∑ c ∈ range (cut - 1), ∑ r ∈ range L0, W (L0 * (c + 1) + r) * ∑ a ∈ range (c + 1), sub a (c - a) (L0 + r)) := by
    intro W
    have hsplit_c : ∀ m, ∑ i ∈ range (m * L0), W i * conv f g i =
        ∑ c ∈ range m, ∑ r ∈ range L0, W (L0 * c + r) * conv f g (L0 * c + r) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
        congr 1; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm m L0]
    rw [hsplit_c cut]
    have hcc : ∀ c ∈ range cut, ∑ r ∈ range L0, W (L0 * c + r) * conv f g (L0 * c + r) =
        (∑ r ∈ range L0, W (L0 * c + r) * ∑ a ∈ range (c + 1), sub a (c - a) r) +
        (if c = 0 then 0 else ∑ r ∈ range L0, W (L0 * c + r) * ∑ a ∈ range c, sub a (c - 1 - a) (L0 + r)) := by
      intro c _
      have hterm : ∀ r ∈ range L0, W (L0 * c + r) * conv f g (L0 * c + r) =
          W (L0 * c + r) * (∑ a ∈ range (c + 1), sub a (c - a) r) +
          W (L0 * c + r) * (if c = 0 then 0 else ∑ a ∈ range c, sub a (c - 1 - a) (L0 + r)) := by
        intro r hr
        rw [chunk_conv_decomp hL0 f g c r (mem_range.mp hr), mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      by_cases hc : c = 0
      · simp [hc]
      · simp [hc]
    rw [Finset.sum_congr rfl hcc, Finset.sum_add_distrib]
    congr 1
    have hcut_eq : cut = (cut - 1) + 1 := by omega
    conv_lhs => rw [hcut_eq, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have hfull_pair : ∀ (d : ℕ) (a : ℕ),
      (∑ r ∈ range L0, sub a (d - a) r) + (∑ r ∈ range L0, sub a (d - a) (L0 + r)) = P_f a * P_g (d - a) ∧
      (∑ r ∈ range L0, (L0 * d + r) * sub a (d - a) r) +
        (∑ r ∈ range L0, (L0 * (d + 1) + r) * sub a (d - a) (L0 + r)) =
        Q_f a * P_g (d - a) + P_f a * Q_g (d - a) + (d * L0) * (P_f a * P_g (d - a)) := by
    intro d a
    have hpq := pq_conv_full L0 (fun i => f (L0 * a + i)) (fun j => g (L0 * (d - a) + j))
    dsimp only at hpq
    have h2L : 2 * L0 = L0 + L0 := by omega
    constructor
    · rw [← Finset.sum_range_add (fun k => sub a (d - a) k) L0 L0, ← h2L]
      exact hpq.1
    · have h1 : ∑ r ∈ range L0, (L0 * d + r) * sub a (d - a) r =
          (L0 * d) * (∑ r ∈ range L0, sub a (d - a) r) + ∑ r ∈ range L0, r * sub a (d - a) r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
      have h2 : ∑ r ∈ range L0, (L0 * (d + 1) + r) * sub a (d - a) (L0 + r) =
          (L0 * d) * (∑ r ∈ range L0, sub a (d - a) (L0 + r)) + ∑ r ∈ range L0, (L0 + r) * sub a (d - a) (L0 + r) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
      have h3 : (∑ r ∈ range L0, r * sub a (d - a) r) + (∑ r ∈ range L0, (L0 + r) * sub a (d - a) (L0 + r)) =
          ∑ k ∈ range (2 * L0), k * sub a (d - a) k := by
        rw [h2L, Finset.sum_range_add]
      have h4 : (∑ r ∈ range L0, sub a (d - a) r) + (∑ r ∈ range L0, sub a (d - a) (L0 + r)) =
          ∑ k ∈ range (2 * L0), sub a (d - a) k := by
        rw [h2L, Finset.sum_range_add]
      rw [h1, h2]
      calc (L0 * d * ∑ r ∈ range L0, sub a (d - a) r + ∑ r ∈ range L0, r * sub a (d - a) r) +
            (L0 * d * ∑ r ∈ range L0, sub a (d - a) (L0 + r) + ∑ r ∈ range L0, (L0 + r) * sub a (d - a) (L0 + r))
          = L0 * d * ((∑ r ∈ range L0, sub a (d - a) r) + (∑ r ∈ range L0, sub a (d - a) (L0 + r))) +
            ((∑ r ∈ range L0, r * sub a (d - a) r) + (∑ r ∈ range L0, (L0 + r) * sub a (d - a) (L0 + r))) := by ring
        _ = L0 * d * (P_f a * P_g (d - a)) + (Q_f a * P_g (d - a) + P_f a * Q_g (d - a)) := by
            rw [h4, h3, hpq.1, hpq.2]
        _ = Q_f a * P_g (d - a) + P_f a * Q_g (d - a) + (d * L0) * (P_f a * P_g (d - a)) := by ring
  have hcut_eq : cut = (cut - 1) + 1 := by omega
  constructor
  · have hd := hdecomp (fun _ => 1)
    simp only [one_mul] at hd
    rw [hd]
    conv_lhs => arg 1; rw [hcut_eq, Finset.sum_range_succ]
    have hbd_eq : ∑ r ∈ range L0, ∑ a ∈ range (cut - 1 + 1), sub a (cut - 1 - a) r = P_bd := by
      rw [← hcut_eq]
    rw [hbd_eq, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm (s := range L0), Finset.sum_comm (s := range L0), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    exact (hfull_pair d a).1
  · have hd := hdecomp id
    dsimp only [id] at hd
    rw [hd]
    conv_lhs => arg 1; rw [hcut_eq, Finset.sum_range_succ]
    have hbd_eq : ∑ r ∈ range L0, (L0 * (cut - 1) + r) * ∑ a ∈ range (cut - 1 + 1), sub a (cut - 1 - a) r =
        Q_bd + ((cut - 1) * L0) * P_bd := by
      rw [← hcut_eq]
      dsimp only [P_bd, Q_bd]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hbd_eq, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro d _
    have hsw1 : ∑ r ∈ range L0, (L0 * d + r) * ∑ a ∈ range (d + 1), sub a (d - a) r =
        ∑ a ∈ range (d + 1), ∑ r ∈ range L0, (L0 * d + r) * sub a (d - a) r := by
      trans ∑ r ∈ range L0, ∑ a ∈ range (d + 1), (L0 * d + r) * sub a (d - a) r
      · apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
      · exact Finset.sum_comm
    have hsw2 : ∑ r ∈ range L0, (L0 * (d + 1) + r) * ∑ a ∈ range (d + 1), sub a (d - a) (L0 + r) =
        ∑ a ∈ range (d + 1), ∑ r ∈ range L0, (L0 * (d + 1) + r) * sub a (d - a) (L0 + r) := by
      trans ∑ r ∈ range L0, ∑ a ∈ range (d + 1), (L0 * (d + 1) + r) * sub a (d - a) (L0 + r)
      · apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
      · exact Finset.sum_comm
    rw [hsw1, hsw2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    exact (hfull_pair d a).2

/-- Exact 48-bit even/odd-lane multiplication for 24-bit words (for pairs where block-level checkBands >= 2^24). -/
def mul24Safe (m24_48 : ℕ) (a b : ℕ) : ℕ × ℕ :=
  let ae := a &&& m24_48
  let ao := (a >>> 24) &&& m24_48
  let be := b &&& m24_48
  let bo := (b >>> 24) &&& m24_48
  (ae * be + ((ao * bo) <<< 48), ae * bo + ao * be)

private theorem word24_as_word48_s2 (n : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 24) (2 * n) f = word (2 ^ 48) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1)) := by
  induction n with
  | zero => simp [word]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, word_split, ih]
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    have hpow : (2 ^ 24 : ℕ) ^ (2 * m) = (2 ^ 48) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hpow]; ring

private theorem conv_even_odd_split (M0 : ℕ) (f g : ℕ → ℕ) :
    let f' := fun i => if i < 2 * M0 then f i else 0
    let g' := fun j => if j < 2 * M0 then g j else 0
    let fe := fun u => if u < M0 then f (2 * u) else 0
    let fo := fun u => if u < M0 then f (2 * u + 1) else 0
    let ge := fun v => if v < M0 then g (2 * v) else 0
    let go := fun v => if v < M0 then g (2 * v + 1) else 0
    (∀ r, conv f' g' (2 * r) = conv fe ge r + (if r = 0 then 0 else conv fo go (r - 1))) ∧
    (∀ r, conv f' g' (2 * r + 1) = conv fe go r + conv fo ge r) := by
  intro f' g' fe fo ge go
  constructor
  · intro r
    unfold conv
    rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal (2 * r)) (fun v => v.1 % 2 = 0)]
    congr 1
    · refine Finset.sum_bij (fun v _ => (v.1 / 2, v.2 / 2)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv ⊢; omega
      · intro a ha b hb h
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      · intro u hu
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hu
        refine ⟨(2 * u.1, 2 * u.2), ?_, Prod.ext (by omega) (by omega)⟩
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
      · intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv
        have hv1 : 2 * (v.1 / 2) = v.1 := by omega
        have hv2 : 2 * (v.2 / 2) = v.2 := by omega
        have hlt1 : (v.1 < 2 * M0) ↔ (v.1 / 2 < M0) := by omega
        have hlt2 : (v.2 < 2 * M0) ↔ (v.2 / 2 < M0) := by omega
        dsimp only [f', g', fe, ge]; simp only [hv1, hv2, hlt1, hlt2]
    · by_cases hr0 : r = 0
      · subst hr0; simp only [Nat.mul_zero, ↓reduceIte]
        apply Finset.sum_eq_zero; intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv; omega
      · rw [ite_eq_right hr0]
        refine Finset.sum_bij (fun v _ => (v.1 / 2, v.2 / 2)) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv ⊢; omega
        · intro a ha b hb h
          simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          exact Prod.ext (by omega) (by omega)
        · intro u hu
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hu
          refine ⟨(2 * u.1 + 1, 2 * u.2 + 1), ?_, Prod.ext (by omega) (by omega)⟩
          simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · intro v hv
          simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv
          have hv1 : 2 * (v.1 / 2) + 1 = v.1 := by omega
          have hv2 : 2 * (v.2 / 2) + 1 = v.2 := by omega
          have hlt1 : (v.1 < 2 * M0) ↔ (v.1 / 2 < M0) := by omega
          have hlt2 : (v.2 < 2 * M0) ↔ (v.2 / 2 < M0) := by omega
          dsimp only [f', g', fo, go]; simp only [hv1, hv2, hlt1, hlt2]
  · intro r
    unfold conv
    rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal (2 * r + 1)) (fun v => v.1 % 2 = 0)]
    congr 1
    · refine Finset.sum_bij (fun v _ => (v.1 / 2, v.2 / 2)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv ⊢; omega
      · intro a ha b hb h
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      · intro u hu
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hu
        refine ⟨(2 * u.1, 2 * u.2 + 1), ?_, Prod.ext (by omega) (by omega)⟩
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
      · intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv
        have hv1 : 2 * (v.1 / 2) = v.1 := by omega
        have hv2 : 2 * (v.2 / 2) + 1 = v.2 := by omega
        have hlt1 : (v.1 < 2 * M0) ↔ (v.1 / 2 < M0) := by omega
        have hlt2 : (v.2 < 2 * M0) ↔ (v.2 / 2 < M0) := by omega
        dsimp only [f', g', fe, go]; simp only [hv1, hv2, hlt1, hlt2]
    · refine Finset.sum_bij (fun v _ => (v.1 / 2, v.2 / 2)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv ⊢; omega
      · intro a ha b hb h
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      · intro u hu
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hu
        refine ⟨(2 * u.1 + 1, 2 * u.2), ?_, Prod.ext (by omega) (by omega)⟩
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
      · intro v hv
        simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hv
        have hv1 : 2 * (v.1 / 2) + 1 = v.1 := by omega
        have hv2 : 2 * (v.2 / 2) = v.2 := by omega
        have hlt1 : (v.1 < 2 * M0) ↔ (v.1 / 2 < M0) := by omega
        have hlt2 : (v.2 < 2 * M0) ↔ (v.2 / 2 < M0) := by omega
        dsimp only [f', g', fo, ge]; simp only [hv1, hv2, hlt1, hlt2]

theorem mul24Safe_spec
    (hmul : ∀ (b n m : ℕ) (f g : ℕ → ℕ),
      word b n f * word b m g =
        word b (n + m) (fun k => conv (fun i => if i < n then f i else 0) (fun j => if j < m then g j else 0) k))
    {M0 : ℕ} (hM0 : 0 < M0) (f g : ℕ → ℕ)
    (hf : ∀ i < 2 * M0, f i < 2 ^ 24) (hg : ∀ j < 2 * M0, g j < 2 ^ 24) :
    let m24_48 := word (2 ^ 48) M0 (fun _ => 2 ^ 24 - 1)
    let f' := fun i => if i < 2 * M0 then f i else 0
    let g' := fun j => if j < 2 * M0 then g j else 0
    let res := mul24Safe m24_48 (word (2 ^ 24) (2 * M0) f) (word (2 ^ 24) (2 * M0) g)
    res.1 = word (2 ^ 48) (2 * M0) (fun r => conv f' g' (2 * r)) ∧
    res.2 = word (2 ^ 48) (2 * M0) (fun r => conv f' g' (2 * r + 1)) := by
  intro m24_48 f' g' res
  have hsplit_eo : ∀ (h : ℕ → ℕ), (∀ i < 2 * M0, h i < 2 ^ 24) →
      (word (2 ^ 24) (2 * M0) h &&& m24_48 = word (2 ^ 48) M0 (fun u => h (2 * u))) ∧
      ((word (2 ^ 24) (2 * M0) h >>> 24) &&& m24_48 = word (2 ^ 48) M0 (fun u => h (2 * u + 1))) := by
    intro h hh
    rw [word24_as_word48_s2]
    have h48 : ∀ u < M0, h (2 * u) + 2 ^ 24 * h (2 * u + 1) < 2 ^ 48 := fun u hu => by
      have h0 := hh (2 * u) (by omega); have h1 := hh (2 * u + 1) (by omega); omega
    constructor
    · rw [M847f.BaseSieve.word_and (w := 48) (by decide) _ _ h48 (fun _ _ => by decide)]
      apply word_congr; intro u hu
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hh (2 * u) (by omega))]
    · rw [M847f.BaseSieve.word_shr_and (w := 48) (s := 24) (k := 24) (by decide) (by decide) _ h48]
      apply word_congr; intro u hu
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24),
        Nat.div_eq_of_lt (hh (2 * u) (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hh (2 * u + 1) (by omega))]
  have hfe := (hsplit_eo f hf).1
  have hfo := (hsplit_eo f hf).2
  have hge := (hsplit_eo g hg).1
  have hgo := (hsplit_eo g hg).2
  have hsp := conv_even_odd_split M0 f g
  dsimp only [res, mul24Safe]
  rw [hfe, hfo, hge, hgo, hmul, hmul, hmul, hmul, show M0 + M0 = 2 * M0 by omega]
  have hshl48 : ∀ (F : ℕ → ℕ), F (2 * M0 - 1) = 0 →
      (word (2 ^ 48) (2 * M0) F <<< 48) = word (2 ^ 48) (2 * M0) (fun r => if r = 0 then 0 else F (r - 1)) := by
    intro F hFtop
    have hlen : 2 * M0 = (2 * M0 - 1) + 1 := by omega
    have htop_eq : word (2 ^ 48) (2 * M0) F = word (2 ^ 48) (2 * M0 - 1) F := by
      conv_lhs => rw [hlen, word_split]
      simp [word, hFtop]
    rw [htop_eq, Nat.shiftLeft_eq]
    have h1 : 2 * M0 = 1 + (2 * M0 - 1) := by omega
    conv_rhs => rw [h1, word_split]
    have hw1 : word (2 ^ 48) 1 (fun r => if r = 0 then 0 else F (r - 1)) = 0 := by
      simp [word]
    rw [hw1, zero_add, pow_one, mul_comm]
    congr 1; apply word_congr; intro j _; simp
  have htop_oo : conv (fun i => if i < M0 then f (2 * i + 1) else 0)
      (fun j => if j < M0 then g (2 * j + 1) else 0) (2 * M0 - 1) = 0 := by
    unfold conv; apply Finset.sum_eq_zero; intro v hv
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    by_cases h1 : v.1 < M0 <;> by_cases h2 : v.2 < M0
    · omega
    · simp [h2]
    · simp [h1]
    · simp [h1]
  constructor
  · rw [hshl48 _ htop_oo, word_add]
    apply word_congr; intro r _
    exact (hsp.1 r).symm
  · rw [word_add]
    apply word_congr; intro r _
    exact (hsp.2 r).symm

theorem mul24Safe_recombine {N : ℕ} {ev od : ℕ} (F : ℕ → ℕ)
    (hev : ev = word (2 ^ 48) N (fun r => F (2 * r)))
    (hod : od = word (2 ^ 48) N (fun r => F (2 * r + 1)))
    (hbd : ∀ k < 2 * N, F k < 2 ^ 48)
    (hchk_ev : (ev &&& word (2 ^ 48) N (fun _ => (2 ^ 24 - 1) <<< 24)) = 0)
    (hchk_od : (od &&& word (2 ^ 48) N (fun _ => (2 ^ 24 - 1) <<< 24)) = 0) :
    ev + (od <<< 24) = word (2 ^ 24) (2 * N) F ∧ ∀ k < 2 * N, F k < 2 ^ 24 := by
  have hlt24_of_and0 : ∀ {x : ℕ}, x < 2 ^ 48 → (x &&& ((2 ^ 24 - 1) <<< 24)) = 0 → x < 2 ^ 24 := by
    intro x hx hand
    have heq : x = x % 2 ^ 24 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj24 : j < 24
      · simp [hj24]
      · simp only [hj24, decide_false, Bool.false_and]
        by_cases hj48 : j < 48
        · have hb := congrArg (fun z : ℕ => z.testBit j) hand
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft,
            Nat.testBit_two_pow_sub_one] at hb
          have hge : 24 ≤ j := by omega
          have hsub : j - 24 < 24 := by omega
          simp only [hge, decide_true, hsub, Bool.and_true] at hb
          exact hb
        · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [heq]; exact Nat.mod_lt x (by decide)
  have hzero_lanes : ∀ (h : ℕ → ℕ), (∀ r < N, h r < 2 ^ 48) →
      (word (2 ^ 48) N h &&& word (2 ^ 48) N (fun _ => (2 ^ 24 - 1) <<< 24)) = 0 →
      ∀ r < N, h r < 2 ^ 24 := by
    intro h hh h0 r hr
    rw [M847f.BaseSieve.word_and (w := 48) (by decide) h _ hh (fun _ _ => by decide)] at h0
    unfold word at h0
    have hterm0 := (Finset.sum_eq_zero_iff.mp h0) r (mem_range.mpr hr)
    have hpow_ne : (2 ^ 48 : ℕ) ^ r ≠ 0 := pow_ne_zero r (by decide)
    have hand0 : (h r &&& ((2 ^ 24 - 1) <<< 24)) = 0 := by
      rcases Nat.mul_eq_zero.mp hterm0 with h1 | h2
      · exact h1
      · exact absurd h2 hpow_ne
    exact hlt24_of_and0 (hh r hr) hand0
  have hev24 := hzero_lanes (fun r => F (2 * r)) (fun r hr => hbd (2 * r) (by omega)) (hev ▸ hchk_ev)
  have hod24 := hzero_lanes (fun r => F (2 * r + 1)) (fun r hr => hbd (2 * r + 1) (by omega)) (hod ▸ hchk_od)
  have hall24 : ∀ k < 2 * N, F k < 2 ^ 24 := fun k hk => by
    by_cases he : k % 2 = 0
    · have hk2 : 2 * (k / 2) = k := by omega
      rw [← hk2]; exact hev24 (k / 2) (by omega)
    · have hk2 : 2 * (k / 2) + 1 = k := by omega
      rw [← hk2]; exact hod24 (k / 2) (by omega)
  refine ⟨?_, hall24⟩
  rw [hev, hod, Nat.shiftLeft_eq, mul_comm _ (2 ^ 24), word_mul_left, word_add, word24_as_word48_s2]


end M847f.Stage2

end

-- ==================== m7e_stage3_glue.lean ====================

/-!
Stage 3 tile-checking and SWAR inequality glue (`M847f.Stage3`):
- Fine 2-bin pair extraction (`lo96`, `hi96`) from `spreadLoop 48 96`,
- Coarse 1-bin parity-aligned extraction (`j0 % 4 = 0` even lanes vs `j0 % 4 = 2` odd lanes) from `spreadLoop 24 192`,
- Exact telescoping cumulative-sum lemmas (`partial_sum_fine`, `partial_sum_coarse`) matching `840 * M * short_hi(j0 + 2*u)`,
- `swar_tile_ineq` linking `all_le 95 1024` (with `lhsWord % (1 <<< (96 * K))`) to the real inequality for all `u < K`,
- `findTileWidth` (fast `K = min 1024 (limit - r)` check + 10-step structural binary search) & spec,
- `short_hi_840M_bound` linking `BinTransfer.weighted_power_bounds` (`k = 1..8`, `eps = 1/840`) to `odd_s - even_s`.
-/

noncomputable section

namespace M847f.Stage3
open M847f.Const

open Finset



theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp only [word, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up; rw [Nat.mul_comm (b ^ n) b]; omega

/-- Packing `2 * n` 24-bit lanes equals packing `n` 48-bit pair lanes `f(2u) + 2^24 * f(2u+1)`. -/
theorem word24_as_word48 (n : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 24) (2 * n) f = word (2 ^ 48) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1)) := by
  induction n with
  | zero => simp [word]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, word_split, ih]
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    have hpow : (2 ^ 24 : ℕ) ^ (2 * m) = (2 ^ 48) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hpow]; ring

/-- Extracting `lo96` and `hi96` from `word (2^96) 1024 (fun u => f(2u) + 2^24 * f(2u+1))`. -/
theorem pair96_lo_hi
    (h_and : ∀ (w n : ℕ), 0 < w → ∀ (f g : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) → (∀ i < n, g i < 2 ^ w) →
      word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i))
    (h_shr_and : ∀ (w n s k : ℕ), 0 < w → s + k ≤ w → ∀ (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) →
      ((word (2 ^ w) n f) >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ k - 1) =
        word (2 ^ w) n (fun i => (f i >>> s) % 2 ^ k))
    {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 2 * n, f i < 2 ^ 24) :
    let w := word (2 ^ 96) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1))
    let m24 := word (2 ^ 96) n (fun _ => 2 ^ 24 - 1)
    w &&& m24 = word (2 ^ 96) n (fun u => f (2 * u)) ∧
    (w >>> 24) &&& m24 = word (2 ^ 96) n (fun u => f (2 * u + 1)) := by
  intro w m24
  have hw_lt : ∀ u < n, f (2 * u) + 2 ^ 24 * f (2 * u + 1) < 2 ^ 96 := fun u hu => by
    have h0 := hf (2 * u) (by omega); have h1 := hf (2 * u + 1) (by omega)
    have : 2 ^ 24 + 2 ^ 24 * 2 ^ 24 < 2 ^ 96 := by decide
    nlinarith
  have hm_lt : ∀ u < n, 2 ^ 24 - 1 < 2 ^ 96 := fun _ _ => by decide
  constructor
  · dsimp only [w, m24]
    rw [h_and 96 n (by decide) _ _ hw_lt hm_lt]
    apply word_congr; intro u hu
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf (2 * u) (by omega))]
  · dsimp only [w, m24]
    rw [h_shr_and 96 n 24 24 (by decide) (by decide) _ hw_lt]
    apply word_congr; intro u hu
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 24),
      Nat.div_eq_of_lt (hf (2 * u) (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hf (2 * u + 1) (by omega))]

/-- Viewing `word (2^192) 512 g` (and its `<<< 96` shift) as 1024-lane 96-bit words! -/
theorem word192_as_word96_even (n : ℕ) (g : ℕ → ℕ) :
    word (2 ^ 192) n g = word (2 ^ 96) (2 * n) (fun u => if u % 2 = 0 then g (u / 2) else 0) := by
  induction n with
  | zero => simp [word]
  | succ m ih =>
    conv_rhs => rw [show 2 * (m + 1) = 2 * m + 2 by omega, word_split]
    rw [word_split (l := m) (h := 1), ih]
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    have hpow : (2 ^ 96 : ℕ) ^ (2 * m) = (2 ^ 192) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hev : (2 * m) % 2 = 0 := by omega
    have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hpow, ite_eq_left hev, ite_eq_right hodd, hdiv]
    ring

theorem word192_shl96_as_word96_odd (n : ℕ) (g : ℕ → ℕ) :
    word (2 ^ 192) n g <<< 96 = word (2 ^ 96) (2 * n) (fun u => if u % 2 = 1 then g (u / 2) else 0) := by
  rw [Nat.shiftLeft_eq]
  induction n with
  | zero => simp [word]
  | succ m ih =>
    conv_rhs => rw [show 2 * (m + 1) = 2 * m + 2 by omega, word_split]
    rw [word_split (l := m) (h := 1), add_mul, ih]
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    have hpow : (2 ^ 96 : ℕ) ^ (2 * m) = (2 ^ 192) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hev : ¬ (2 * m) % 2 = 1 := by omega
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hpow, ite_eq_right hev, ite_eq_left hodd, hdiv]
    ring

/-- Exact telescoping cumulative-sum formula for fine `k ∈ {2, 3, 4, 5}` (2 bins per lane `u`). -/
theorem partial_sum_fine (f : ℕ → ℕ) (p a c u : ℕ) :
    (∑ v ∈ range (u + 1),
      ((a + c * p) * (f (p + 2 * v) + f (p + 2 * v + 1)) + c * f (p + 2 * v + 1) +
        v * (2 * c * (f (p + 2 * v) + f (p + 2 * v + 1))))) =
    a * (∑ i ∈ range (2 * (u + 1)), f (p + i)) +
    c * (∑ i ∈ range (2 * (u + 1)), (p + i) * f (p + i)) := by
  induction u with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, Finset.sum_range_add, Finset.sum_range_add]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : p + (2 * (m + 1) + 0) = p + 2 * (m + 1) := by omega
    have h2 : p + (2 * (m + 1) + 1) = p + 2 * (m + 1) + 1 := by omega
    rw [h1, h2]; ring

/-- Exact telescoping cumulative-sum formula for coarse `k ∈ {6, 7, 8}` when `j0 % 4 = 0` (even lanes `u = 2m`). -/
theorem partial_sum_coarse_even (g : ℕ → ℕ) (p a c u : ℕ) :
    let vf := fun v => if v % 2 = 0 then g (p + v / 2) else 0
    (∑ v ∈ range (u + 1), ((a + c * (4 * p)) * vf v + v * (2 * c * vf v))) =
    a * (∑ m ∈ range (u / 2 + 1), g (p + m)) +
    c * (∑ m ∈ range (u / 2 + 1), (4 * (p + m)) * g (p + m)) := by
  intro vf
  induction u with
  | zero =>
    simp [vf]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hev : (m + 1) % 2 = 0
    · have hdiv1 : (m + 1) / 2 = m / 2 + 1 := by omega
      have hmul : 4 * (p + (m / 2 + 1)) = 4 * p + 2 * (m + 1) := by omega
      conv_rhs => rw [hdiv1]; arg 1; arg 2; rw [Finset.sum_range_succ]
      conv_rhs => arg 2; arg 2; rw [Finset.sum_range_succ]
      simp only [vf, hev, ↓reduceIte, hdiv1]
      rw [hmul]; ring
    · have hdiv1 : (m + 1) / 2 = m / 2 := by omega
      rw [hdiv1]
      simp only [vf, hev, ↓reduceIte, mul_zero, add_zero]

/-- Exact telescoping cumulative-sum formula for coarse `k ∈ {6, 7, 8}` when `j0 % 4 = 2` (odd lanes `u = 2m + 1`, `1 ≤ p`). -/
theorem partial_sum_coarse_odd (g : ℕ → ℕ) (p a c u : ℕ) (hp : 1 ≤ p) :
    let vf := fun v => if v % 2 = 1 then g (p + v / 2) else 0
    (∑ v ∈ range (u + 1), ((a + c * (4 * p - 2)) * vf v + v * (2 * c * vf v))) =
    a * (∑ m ∈ range ((u + 1) / 2), g (p + m)) +
    c * (∑ m ∈ range ((u + 1) / 2), (4 * (p + m)) * g (p + m)) := by
  intro vf
  induction u with
  | zero =>
    simp [vf]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hodd : (m + 1) % 2 = 1
    · have hdiv1 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have hdiv2 : (m + 1) / 2 = m / 2 := by omega
      have hmul : 4 * (p + (m + 1) / 2) = (4 * p - 2) + 2 * (m + 1) := by omega
      rw [hdiv1, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [vf, hodd, ↓reduceIte]
      rw [hmul]; ring
    · have hdiv1 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      rw [hdiv1]
      simp only [vf, hodd, ↓reduceIte, mul_zero, add_zero]

/-- Low-`K` lane masking of a 1024-lane 96-bit word zeros lanes `K ≤ u < 1024` and preserves lanes `u < K`. -/
theorem mask_low_lanes96 {K : ℕ} (hK : K ≤ 1024) (f : ℕ → ℕ) (hf : ∀ u < 1024, f u < 2 ^ 96) :
    word (2 ^ 96) 1024 f % ((1 : ℕ) <<< (96 * K)) =
      word (2 ^ 96) 1024 (fun u => if u < K then f u else 0) := by
  have hlen : 1024 = K + (1024 - K) := by omega
  have h1 : word (2 ^ 96) 1024 f % ((1 : ℕ) <<< (96 * K)) = word (2 ^ 96) K f := by
    rw [hlen, word_split, Nat.one_shiftLeft, pow_mul]
    have hlo : word (2 ^ 96) K f < (2 ^ 96) ^ K := word_bound _ _ _ (fun u hu => hf u (by omega))
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  rw [h1]
  conv_rhs => rw [hlen, word_split]
  have hlo2 : word (2 ^ 96) K (fun u => if u < K then f u else 0) = word (2 ^ 96) K f :=
    word_congr (fun u hu => by simp [hu])
  have hhi2 : word (2 ^ 96) (1024 - K) (fun j => if K + j < K then f (K + j) else 0) = 0 := by
    unfold word; apply Finset.sum_eq_zero; intro j _; simp
  rw [hlo2, hhi2, Nat.mul_zero, Nat.add_zero]

/-- Exact SWAR tile check soundness: if `all_le 95 1024` passes on masked LHS vs RHS, then
    `(baseOdd + deltaOdd u : ℝ) - (baseEven + deltaEven u : ℝ) ≤ (A_tile : ℝ) + (B_tile : ℝ) * u` for all `u < K`! -/
theorem swar_tile_ineq
    (halle : ∀ (f g : ℕ → ℕ),
      (∀ u < 1024, f u < 2 ^ 95) → (∀ u < 1024, g u < 2 ^ 95) →
      ((word (2 ^ 96) 1024 (fun _ => 2 ^ 95) + word (2 ^ 96) 1024 g - word (2 ^ 96) 1024 f) &&&
        word (2 ^ 96) 1024 (fun _ => 2 ^ 95) = word (2 ^ 96) 1024 (fun _ => 2 ^ 95)) →
      ∀ u < 1024, f u ≤ g u)
    {K baseOdd baseEven : ℕ} {A_tile B_tile : ℤ} {deltaOdd deltaEven : ℕ → ℕ}
    (hK : K ≤ 1024)
    (hodd_bd : ∀ u < 1024, deltaOdd u < 2 ^ 94)
    (heven_bd : ∀ u < 1024, deltaEven u < 2 ^ 94)
    (hCneg : (-(A_tile + (baseEven : ℤ) - (baseOdd : ℤ))).toNat + 1024 * (-B_tile).toNat < 2 ^ 94)
    (hCpos : (A_tile + (baseEven : ℤ) - (baseOdd : ℤ)).toNat + 1024 * B_tile.toNat < 2 ^ 94)
    (hcheck :
      let C0 : ℤ := A_tile + (baseEven : ℤ) - (baseOdd : ℤ)
      let C_pos := C0.toNat; let C_neg := (-C0).toNat
      let B_pos := B_tile.toNat; let B_neg := (-B_tile).toNat
      let ones := word (2 ^ 96) 1024 (fun _ => 1)
      let idx := word (2 ^ 96) 1024 (fun u => u)
      let guard := word (2 ^ 96) 1024 (fun _ => 2 ^ 95)
      let lhs := (word (2 ^ 96) 1024 deltaOdd + C_neg * ones + B_neg * idx) % ((1 : ℕ) <<< (96 * K))
      let rhs := word (2 ^ 96) 1024 deltaEven + C_pos * ones + B_pos * idx
      ((guard + rhs - lhs) &&& guard) = guard) :
    ∀ u < K, ((baseOdd + deltaOdd u : ℕ) : ℝ) - ((baseEven + deltaEven u : ℕ) : ℝ) ≤
      (A_tile : ℝ) + (B_tile : ℝ) * (u : ℝ) := by
  dsimp only at hcheck
  set C0 : ℤ := A_tile + (baseEven : ℤ) - (baseOdd : ℤ)
  let C_pos := C0.toNat; let C_neg := (-C0).toNat
  let B_pos := B_tile.toNat; let B_neg := (-B_tile).toNat
  let lf := fun u => deltaOdd u + C_neg + B_neg * u
  let rf := fun u => deltaEven u + C_pos + B_pos * u
  have hlf95 : ∀ u < 1024, lf u < 2 ^ 95 := fun u hu => by
    have h1 := hodd_bd u hu
    have h2 : B_neg * u ≤ 1024 * B_neg := by nlinarith
    have hpow : 2 ^ 94 + 2 ^ 94 = 2 ^ 95 := by decide
    dsimp [lf, C_neg, B_neg] at h2 ⊢; omega
  have hrf95 : ∀ u < 1024, rf u < 2 ^ 95 := fun u hu => by
    have h1 := heven_bd u hu
    have h2 : B_pos * u ≤ 1024 * B_pos := by nlinarith
    have hpow : 2 ^ 94 + 2 ^ 94 = 2 ^ 95 := by decide
    dsimp [rf, C_pos, B_pos] at h2 ⊢; omega
  have hlhs_eq : (word (2 ^ 96) 1024 deltaOdd + C_neg * word (2 ^ 96) 1024 (fun _ => 1) +
        B_neg * word (2 ^ 96) 1024 (fun u => u)) = word (2 ^ 96) 1024 lf := by
    rw [word_mul_left, word_mul_left, word_add, word_add]
    apply word_congr; intro u _; dsimp [lf]; ring
  have hrhs_eq : (word (2 ^ 96) 1024 deltaEven + C_pos * word (2 ^ 96) 1024 (fun _ => 1) +
        B_pos * word (2 ^ 96) 1024 (fun u => u)) = word (2 ^ 96) 1024 rf := by
    rw [word_mul_left, word_mul_left, word_add, word_add]
    apply word_congr; intro u _; dsimp [rf]; ring
  rw [hlhs_eq, hrhs_eq, mask_low_lanes96 hK lf (fun u hu => lt_trans (hlf95 u hu) (by decide))] at hcheck
  have hle_all := halle (fun u => if u < K then lf u else 0) rf
    (fun u hu => by split_ifs; exact hlf95 u hu; decide) hrf95 hcheck
  intro u hu
  have hle := hle_all u (by omega)
  simp only [hu, ↓reduceIte] at hle
  have hleZ : (deltaOdd u : ℤ) + (C_neg : ℤ) + (B_neg : ℤ) * (u : ℤ) ≤
      (deltaEven u : ℤ) + (C_pos : ℤ) + (B_pos : ℤ) * (u : ℤ) := by exact_mod_cast hle
  have hCsplit : (C_pos : ℤ) - (C_neg : ℤ) = C0 := by
    dsimp [C_pos, C_neg]; omega
  have hBsplit : (B_pos : ℤ) - (B_neg : ℤ) = B_tile := by
    dsimp [B_pos, B_neg]; omega
  have hineqZ : ((baseOdd + deltaOdd u : ℕ) : ℤ) - ((baseEven + deltaEven u : ℕ) : ℤ) ≤
      A_tile + B_tile * (u : ℤ) := by
    have : (B_pos : ℤ) * (u : ℤ) - (B_neg : ℤ) * (u : ℤ) = B_tile * (u : ℤ) := by
      rw [← sub_mul, hBsplit]
    dsimp [C0] at hCsplit
    push_cast
    linarith
  exact_mod_cast hineqZ

/-- Structural 10-step binary search for tile width `K` (`1 ≤ K ≤ min 1024 (limit - r)`),
    with a fast 1-check path for full `K = min 1024 (limit - r)`. -/
def bsearchWidth (chk : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo then lo
      else
        let mid := (lo + hi + 1) / 2
        if chk mid then bsearchWidth chk fuel mid hi
        else bsearchWidth chk fuel lo (mid - 1)

def findTileWidth (chk : ℕ → Bool) (maxK : ℕ) : ℕ :=
  if chk maxK then maxK
  else bsearchWidth chk 10 1 maxK

private theorem bsearchWidth_spec (chk : ℕ → Bool) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → chk lo = true →
      let k := bsearchWidth chk fuel lo hi
      lo ≤ k ∧ k ≤ hi ∧ chk k = true := by
  intro fuel
  induction fuel with
  | zero => intro lo hi hle hlo; exact ⟨le_rfl, hle, hlo⟩
  | succ fuel ih =>
    intro lo hi hle hlo
    unfold bsearchWidth
    by_cases hdone : hi ≤ lo
    · rw [ite_eq_left hdone]; exact ⟨le_rfl, hle, hlo⟩
    · rw [ite_eq_right hdone]
      let mid := (lo + hi + 1) / 2
      have hmid_lo : lo < mid := by dsimp [mid]; omega
      have hmid_hi : mid ≤ hi := by dsimp [mid]; omega
      cases hchk : chk ((lo + hi + 1) / 2) with
      | true =>
        simp only [hchk, ↓reduceIte]
        have hr := ih mid hi hmid_hi hchk
        dsimp only [mid] at hr
        exact ⟨le_trans hmid_lo.le hr.1, hr.2.1, hr.2.2⟩
      | false =>
        simp only [hchk, Bool.false_eq_true, ↓reduceIte]
        have hr := ih lo (mid - 1) (by omega) hlo
        dsimp only [mid] at hr
        exact ⟨hr.1, le_trans hr.2.1 (by omega), hr.2.2⟩

theorem findTileWidth_spec (chk : ℕ → Bool) {maxK : ℕ} (h1 : 1 ≤ maxK) (hchk1 : chk 1 = true) :
    let K := findTileWidth chk maxK
    1 ≤ K ∧ K ≤ maxK ∧ chk K = true := by
  unfold findTileWidth
  cases hmax : chk maxK with
  | true => exact ⟨h1, le_rfl, hmax⟩
  | false => exact bsearchWidth_spec chk 10 1 maxK h1 hchk1

/-- Coarse `s = 4` index upper bound equivalence for `S_hi` (`k = 7`, `7 * off + 4 * ic ≤ j`). -/
theorem filter_coarse_hi (j base : ℕ) (hdiv : 4 ∣ base) (hge : base ≤ j) :
    (range (j + 1)).filter (fun i => base + 4 * i ≤ j) = range ((j - base) / 4 + 1) := by
  ext i
  simp only [mem_filter, mem_range]
  obtain ⟨q, rfl⟩ := hdiv
  omega

/-- Coarse `s = 4` index upper bound equivalence for `S_lo` (`k ∈ {6, 8}`, `k*off + 4*ic + 4*k ≤ j`). -/
theorem filter_coarse_lo (j base : ℕ) (hdiv : 4 ∣ base) :
    (range (j + 1)).filter (fun i => base + 4 * i ≤ j) =
      if base ≤ j then range ((j - base) / 4 + 1) else ∅ := by
  ext i
  by_cases hge : base ≤ j
  · simp only [hge, ↓reduceIte, mem_filter, mem_range]; obtain ⟨q, rfl⟩ := hdiv; omega
  · simp only [hge, ↓reduceIte, mem_filter, mem_range, notMem_empty, iff_false]; omega

/-- Fine `s = 1` index upper bound equivalence (`base + i ≤ j`). -/
theorem filter_fine (j base : ℕ) (hge : base ≤ j) :
    (range (j + 1)).filter (fun i => base + 1 * i ≤ j) = range (j - base + 1) := by
  ext i; simp only [mem_filter, mem_range, Nat.one_mul]; omega

/-- Exact conversion of `840 * M * (1 / k) * ∑_{i < N} highWeight M off s k i * f i` to integer form. -/
theorem highWeight_840M_eq {k s c N : ℕ} (hk : 0 < k) (hck : c * k = 840) (f : ℕ → ℕ) :
    (840 * M : ℝ) * ((1 / (k : ℝ)) *
      ∑ i ∈ range N, (((k * off + s * i + k * s : ℕ) : ℝ) / (M : ℝ)) * (f i : ℝ)) =
    ((c * ((k * off + k * s) * (∑ i ∈ range N, f i) + (∑ i ∈ range N, (s * i) * f i)) : ℕ) : ℝ) := by
  have hMpos : (M : ℝ) ≠ 0 := by norm_num [M]
  have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hckR : (c : ℝ) * (k : ℝ) = 840 := by exact_mod_cast hck
  rw [Finset.mul_sum, Finset.mul_sum]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h840 : (840 : ℝ) / (k : ℝ) = (c : ℝ) := by rw [← hckR]; field_simp [hkpos]
  calc (840 * (M : ℝ)) * ((1 / (k : ℝ)) * ((((k : ℝ) * (off : ℝ) + (s : ℝ) * (i : ℝ) + (k : ℝ) * (s : ℝ)) / (M : ℝ)) * (f i : ℝ)))
      = ((840 : ℝ) / (k : ℝ)) * (((k : ℝ) * (off : ℝ) + (s : ℝ) * (i : ℝ) + (k : ℝ) * (s : ℝ)) * (f i : ℝ)) := by
          field_simp [hMpos, hkpos]
    _ = (c : ℝ) * (((k : ℝ) * (off : ℝ) + (k : ℝ) * (s : ℝ)) * (f i : ℝ)) +
          (c : ℝ) * ((s : ℝ) * (i : ℝ) * (f i : ℝ)) := by rw [h840]; ring

/-- Exact conversion of `840 * M * (1 / k) * ∑_{i < N} lowWeight M off s k (1/840) i * f i` to integer form! -/
theorem lowWeight_840M_eq {k s c N : ℕ} (hk : 0 < k) (hck : c * k = 840) (f : ℕ → ℕ) :
    (840 * M : ℝ) * ((1 / (k : ℝ)) *
      ∑ i ∈ range N, ((((k * off + s * i : ℕ) : ℝ) - (k : ℝ) * (1 / 280 : ℝ)) / (M : ℝ)) * (f i : ℝ)) =
    (((840 * off - 3) * (∑ i ∈ range N, f i) + c * (∑ i ∈ range N, (s * i) * f i) : ℕ) : ℝ) := by
  have hMpos : (M : ℝ) ≠ 0 := by norm_num [M]
  have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hckR : (c : ℝ) * (k : ℝ) = 840 := by exact_mod_cast hck
  have h3le : 3 ≤ 840 * off := by decide
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3le]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h840 : (840 : ℝ) / (k : ℝ) = (c : ℝ) := by rw [← hckR]; field_simp [hkpos]
  calc (840 * (M : ℝ)) * ((1 / (k : ℝ)) * (((((k : ℝ) * (off : ℝ) + (s : ℝ) * (i : ℝ)) - (k : ℝ) * (1 / 280 : ℝ)) / (M : ℝ)) * (f i : ℝ)))
      = ((840 : ℝ) * (off : ℝ) - 3 + ((840 : ℝ) / (k : ℝ)) * ((s : ℝ) * (i : ℝ))) * (f i : ℝ) := by
          field_simp [hMpos, hkpos]; ring
    _ = (840 * (off : ℝ) - 3) * (f i : ℝ) + (c : ℝ) * ((s : ℝ) * (i : ℝ) * (f i : ℝ)) := by
          rw [h840]; ring

end M847f.Stage3

end

