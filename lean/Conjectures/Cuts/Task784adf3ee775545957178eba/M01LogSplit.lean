import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

noncomputable section

namespace T784.LogSplit

open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

def wheel : ℕ := 7420738134810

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

theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B + 1) := by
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

theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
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

theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]

theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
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

def wheelPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

theorem wheel_eq_prod : wheel = wheelPrimes.prod := by decide

theorem wheelPrimes_prime : ∀ p ∈ wheelPrimes, Nat.Prime p := by
  have chk : wheelPrimes.all (fun p => decide p.Prime) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp chk p hp)

def atoms (B : ℕ) : AF := shortFactors (rough wheel ζ) B - 1

theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 41 := by
  have small : ∀ k : Fin 41, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n = 1 := small ⟨n, hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]

theorem above_pow {A : AF} (ha : above A 41) (k : ℕ) :
    above (A ^ k) (41 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

theorem power_rule (A : AF) (k : ℕ) :
    D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring

theorem coefficient (A : AF) (n k : ℕ) :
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
    (hV : shortFactors (rough wheel ζ) B * V = 1) (n : ℕ) (hn : n < 41 ^ 9) :
    (D (shortFactors (rough wheel ζ) B) * V) n =
      ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B ^ (k + 1)) n := by
  let A := atoms B
  let G : AF := 1 - A + A ^ 2 - A ^ 3 + A ^ 4 - A ^ 5 + A ^ 6 - A ^ 7
  have ha : above A 41 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel ζ) B) := by
    dsimp [A, atoms]; rw [deriv_sub, deriv_one, sub_zero]
  have hAV : (1 + A) * V = 1 := by simpa [A, atoms] using hV
  have hpoly : G * (1 + A) = 1 - A ^ 8 := by dsimp [G]; ring
  have diff : D A * V - D A * G = D A * A ^ 8 * V := by
    calc
      _ = D A * V - D A * G * ((1 + A) * V) := by rw [hAV, mul_one]
      _ = D A * (1 - G * (1 + A)) * V := by ring
      _ = _ := by rw [hpoly]; ring
  have hz : above (D A * A ^ 8 * V) (41 ^ 9) := by
    simpa only [Nat.mul_one, show 41 * 41 ^ 8 = (41 : ℕ) ^ 9 by decide] using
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

theorem prime_power_sum_le (p x : ℕ) (hp : Nat.Prime p) (hx : 1 ≤ x) :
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
      12 * Real.log (x : ℝ) := by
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
    _ = 12 * Real.log (x : ℝ) := by
          have hc : wheelPrimes.toFinset.card = 12 := by decide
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

namespace MonotonicityBridge

theorem psi_lower_of_grid_range
    (a b : ℕ) (c d : ℝ) (hc : c ≤ 1) (hd : 0 ≤ d)
    (g : ℕ → ℕ) (N : ℕ) (hN : 0 < N)
    (hmin : g 0 ≤ a)
    (hmax : b ≤ g N)
    (hgrid : ∀ j < N,
      (1 - c) * (g (j + 1) : ℝ) - d * Real.sqrt (g j : ℝ) ≤ Chebyshev.psi (g j : ℝ)) :
    ∀ n : ℕ, a ≤ n → n ≤ b →
      (1 - c) * (n : ℝ) - d * Real.sqrt (n : ℝ) ≤ Chebyshev.psi (n : ℝ) := by
  intro n hna hnb
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ n ≤ g k := ⟨N, hN, le_rfl, hnb.trans hmax⟩
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  let j := k - 1
  have hjN : j < N := by omega
  have hk_eq : j + 1 = k := by omega
  have hgj_le : g j ≤ n := by
    by_cases hj0 : j = 0
    · rw [hj0]
      exact hmin.trans hna
    · have hj_lt : j < k := by omega
      have hnot := Nat.find_min hex hj_lt
      by_contra! hlt
      exact hnot ⟨by omega, by omega, hlt.le⟩
  have hn_le_next : n ≤ g (j + 1) := by
    rw [hk_eq]
    exact hk.2.2
  have hpsi_le : Chebyshev.psi (g j : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast hgj_le)
  have hlin : (1 - c) * (n : ℝ) ≤ (1 - c) * (g (j + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn_le_next) (sub_nonneg.mpr hc)
  have hsqrt : d * Real.sqrt (g j : ℝ) ≤ d * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hgj_le)) hd
  have hcell := hgrid j hjN
  linarith only [hcell, hpsi_le, hlin, hsqrt]

theorem psi_lower_of_grid
    (g : ℕ → ℕ) (N : ℕ) (hN : 0 < N)
    (hmin : g 0 ≤ 10 ^ 12)
    (hmax : 10 ^ 13 ≤ g N)
    (hgrid : ∀ j < N,
      (1 - 2964e-9 : ℝ) * (g (j + 1) : ℝ) - 0.83 * Real.sqrt (g j : ℝ) ≤
        Chebyshev.psi (g j : ℝ)) :
    ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 13 →
      (1 - 2964e-9 : ℝ) * (n : ℝ) - 0.83 * Real.sqrt (n : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
  psi_lower_of_grid_range (10 ^ 12) (10 ^ 13) 2964e-9 0.83 (by norm_num) (by norm_num)
    g N hN hmin hmax hgrid

end MonotonicityBridge

end T784.LogSplit

end
