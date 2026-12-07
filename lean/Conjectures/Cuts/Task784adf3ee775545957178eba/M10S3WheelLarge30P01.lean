import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M09S2FusionBridge

noncomputable section

namespace T784G4.Stage3.WheelLarge30

open Finset MeasureTheory intervalIntegral ArithmeticFunction
open scoped Interval ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

def wheel : ℕ := 7420738134810
def B : ℕ := 2 ^ 30
def Q56 : ℕ := 2 ^ 56
def DMax : ℕ := 9314

def alpha37 : ℝ := (477757440 : ℝ) / 3212440751
def err37 : ℝ := (3464 : ℝ) / 25

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b
def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b ^ i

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

theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b)
    (val : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) :
    (word b n f / b ^ i) % b = f i := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound b i f hb (fun j hj => val j (by omega))
  have v := val i hi
  have bp : 0 < b ^ i := Nat.pow_pos hb
  rw [eq, word_split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, word_split]
  simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one,
    pow_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v]

def lane (w i x : ℕ) : ℕ := (x >>> (w * i)) % (2 ^ w)

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp [word, Finset.mul_sum, mul_assoc]

theorem high_bit {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : w * n ≤ t) :
    (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f (Nat.two_pow_pos _) hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i

theorem prefix_identity (f : ℕ → ℕ) (n b : ℕ) (hb : 1 ≤ b) :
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

theorem digit_bit {i n k : ℕ} (hi : i < n) (f : ℕ → ℕ)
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

def repBit : ℕ → ℕ → ℕ → ℕ
  | 0, seed, _ => seed
  | k + 1, seed, step =>
      let prev := repBit k seed step
      prev ||| (prev <<< (step <<< k))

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
    have hsh : step <<< k = step * 2 ^ k := Nat.shiftLeft_eq step k
    simp only [repBit, hsh, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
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

def period17 : ℕ := 510510
def slope17 : ℕ := 92160
def hit17 (n : ℕ) : ℕ := if n.Coprime period17 then 1 else 0
def mark (p k : ℕ) : ℕ := repBit k 1 (64 * p)

theorem mark_spec {p k i j : ℕ} (hp : 0 < p) (cover : period17 ≤ p * 2 ^ k)
    (hi : i < period17) (hj : j < 64) :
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

def bad17 : ℕ :=
  mark 2 18 ||| mark 3 18 ||| mark 5 17 ||| mark 7 17 |||
  mark 11 16 ||| mark 13 16 ||| mark 17 15

abbrev b64 : ℕ := 2 ^ 64
def top17 (n : ℕ) : ℕ := (1 : ℕ) <<< (64 * n)
theorem top17_eq (n : ℕ) : top17 n = b64 ^ n := by rw [top17, Nat.one_shiftLeft, pow_mul]

def allSlots17 : ℕ := (top17 period17 - 1) / (b64 - 1)
def mask17 : ℕ := (allSlots17 ^^^ (allSlots17 &&& bad17)) % top17 period17

theorem exclude17 (i : ℕ) : i.Coprime period17 ↔
    i % 2 ≠ 0 ∧ i % 3 ≠ 0 ∧ i % 5 ≠ 0 ∧ i % 7 ≠ 0 ∧ i % 11 ≠ 0 ∧ i % 13 ≠ 0 ∧ i % 17 ≠ 0 := by
  have atp (p : ℕ) (hp : p.Prime) : i.Coprime p ↔ i % p ≠ 0 := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [show period17 = 2 * (3 * (5 * (7 * (11 * (13 * 17))))) by decide]
  simp only [Nat.coprime_mul_iff_right, atp 2 (by decide), atp 3 (by decide),
    atp 5 (by decide), atp 7 (by decide), atp 11 (by decide), atp 13 (by decide), atp 17 (by decide)]

theorem allSlots17_eq : allSlots17 = word b64 period17 (fun _ => 1) := by
  unfold allSlots17
  rw [top17_eq]
  exact ones period17 b64 (by decide)

theorem allSlots17_bit {i j : ℕ} (hi : i < period17) (hj : j < 64) :
    allSlots17.testBit (64 * i + j) = true ↔ j = 0 := by
  rw [allSlots17_eq]
  have hv : ∀ r < period17, (1 : ℕ) < 2 ^ 64 := fun _ _ => by decide
  have h := congrArg (fun z : ℕ => z.testBit j) (lane_word 64 period17 (fun _ => 1) hv hi)
  simp only [lane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
    Nat.testBit_shiftRight] at h
  rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem mask17_word : mask17 = word b64 period17 hit17 := by
  have hv : ∀ i < period17, hit17 i < 2 ^ 64 := by intro i _; unfold hit17; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < 64 * period17
  · let i := t / 64
    let j := t % 64
    have hi : i < period17 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).2 (by simpa [mul_comm] using small)
    have hj : j < 64 := Nat.mod_lt _ (by decide)
    have eq : 64 * i + j = t := Nat.div_add_mod t 64
    have h := congrArg (fun z : ℕ => z.testBit j) (lane_word 64 period17 hit17 hv hi)
    simp only [lane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
      Nat.testBit_shiftRight] at h
    rw [← eq]
    apply Bool.eq_iff_iff.mpr
    rw [h]
    have del (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ ¬ y = true := by
      cases x <;> cases y <;> decide
    have width : 64 * i + j < 64 * period17 := by omega
    have spec {p k : ℕ} (hp : 0 < p) (cov : period17 ≤ p * 2 ^ k) := mark_spec hp cov hi hj
    simp only [mask17, top17, bad17, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, width, decide_true,
      Bool.true_and, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, del, Bool.or_eq_true,
      allSlots17_bit hi hj,
      spec (p := 2) (k := 18) (by decide) (by decide),
      spec (p := 3) (k := 18) (by decide) (by decide),
      spec (p := 5) (k := 17) (by decide) (by decide),
      spec (p := 7) (k := 17) (by decide) (by decide),
      spec (p := 11) (k := 16) (by decide) (by decide),
      spec (p := 13) (k := 16) (by decide) (by decide),
      spec (p := 17) (k := 15) (by decide) (by decide)]
    by_cases hc : i.Coprime period17
    · rw [hit17, ite_eq_left hc, Nat.testBit_one_eq_true_iff_self_eq_zero]
      have hex := (exclude17 i).mp hc
      rcases eq_or_ne j 0 with hj0 | hj0
      · simp [hj0, hex]
      · simp [hj0]
    · rw [hit17, ite_eq_right hc, Nat.zero_testBit]
      have hex : ¬ (i % 2 ≠ 0 ∧ i % 3 ≠ 0 ∧ i % 5 ≠ 0 ∧ i % 7 ≠ 0 ∧ i % 11 ≠ 0 ∧
          i % 13 ≠ 0 ∧ i % 17 ≠ 0) := fun h => hc ((exclude17 i).mpr h)
      rcases eq_or_ne j 0 with hj0 | hj0
      · simp only [hj0, true_and, Bool.false_eq_true, iff_false]
        intro h
        push Not at h
        exact hex ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · simp [hj0]
  · simp only [mask17, top17, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, small, decide_false, Bool.false_and]
    exact (high_bit hit17 hv (Nat.le_of_not_gt small)).symm

set_option maxRecDepth 8192 in
def unitWord17 : ℕ := (top17 period17 - 1) / (b64 - 1)
set_option maxRecDepth 8192 in
def indexWord17 : ℕ := (period17 * top17 period17 - unitWord17) / (b64 - 1) - unitWord17
set_option maxRecDepth 8192 in
def guard17 : ℕ := unitWord17 * 2 ^ 63

def wheelCount (w : ℕ) (t : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w)).card

def period19 : ℕ := 19 * period17
def slope19 : ℕ := 18 * slope17
def hit19 (n : ℕ) : ℕ := if n.Coprime period19 then 1 else 0
def before19 (n : ℕ) : ℕ := total hit19 n

def mark19 : ℕ := mark 19 15
def rem19 (b : ℕ) : ℕ := (19 - (b * period17) % 19) % 19

def mask19Chunk (m17 m19 : ℕ) (b : ℕ) : ℕ :=
  let bad := m19 <<< (64 * rem19 b)
  m17 ^^^ (m17 &&& bad)

theorem hit19_chunk_iff (b i : ℕ) :
    (b * period17 + i).Coprime period19 ↔ i.Coprime period17 ∧ (b * period17 + i) % 19 ≠ 0 := by
  unfold period19
  rw [Nat.coprime_mul_iff_right]
  have h19 : (b * period17 + i).Coprime 19 ↔ (b * period17 + i) % 19 ≠ 0 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 19).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have h17 : (b * period17 + i).Coprime period17 ↔ i.Coprime period17 := by
    rw [Nat.add_comm, Nat.coprime_add_mul_right_left]
  tauto

theorem rem19_iff (b i : ℕ) :
    (rem19 b ≤ i ∧ (i - rem19 b) % 19 = 0) ↔ (b * period17 + i) % 19 = 0 := by
  unfold rem19; omega

theorem mask19Chunk_word (b : ℕ) :
    mask19Chunk mask17 mark19 b = word b64 period17 (fun i => hit19 (b * period17 + i)) := by
  have hv17 : ∀ i < period17, hit17 i < 2 ^ 64 := fun i _ => by unfold hit17; split <;> decide
  have hv19 : ∀ i < period17, hit19 (b * period17 + i) < 2 ^ 64 := fun i _ => by unfold hit19; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < 64 * period17
  · let i := t / 64
    let j := t % 64
    have hi : i < period17 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).2 (by simpa [mul_comm] using small)
    have hj : j < 64 := Nat.mod_lt _ (by decide)
    have eq : 64 * i + j = t := Nat.div_add_mod t 64
    have h17 := congrArg (fun z : ℕ => z.testBit j) (lane_word 64 period17 hit17 hv17 hi)
    have h19 := congrArg (fun z : ℕ => z.testBit j) (lane_word 64 period17 (fun i => hit19 (b * period17 + i)) hv19 hi)
    simp only [lane, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and, Nat.testBit_shiftRight] at h17 h19
    rw [← eq]
    apply Bool.eq_iff_iff.mpr
    have del (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ ¬ y = true := by
      cases x <;> cases y <;> decide
    rw [mask19Chunk, Nat.testBit_xor, Nat.testBit_and, del, mask17_word, h17, h19]
    rcases eq_or_ne j 0 with hj0 | hj0
    · rw [hj0]
      have hbad : (mark19 <<< (64 * rem19 b)).testBit (64 * i + 0) = true ↔ (b * period17 + i) % 19 = 0 := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨hle, htb⟩
          have hri : rem19 b ≤ i := by omega
          have hsub : 64 * i + 0 - 64 * rem19 b = 64 * (i - rem19 b) + 0 := by omega
          rw [hsub, mark19, mark_spec (p := 19) (k := 15) (by decide) (by decide) (by omega) (by decide)] at htb
          exact (rem19_iff b i).mp ⟨hri, htb.1⟩
        · intro hmod
          have hri := (rem19_iff b i).mpr hmod
          refine ⟨by omega, ?_⟩
          have hsub : 64 * i + 0 - 64 * rem19 b = 64 * (i - rem19 b) + 0 := by omega
          rw [hsub, mark19, mark_spec (p := 19) (k := 15) (by decide) (by decide) (by omega) (by decide)]
          exact ⟨hri.2, rfl⟩
      rw [hbad]
      unfold hit17 hit19
      have hc := hit19_chunk_iff b i
      by_cases h1 : i.Coprime period17 <;> by_cases h2 : (b * period17 + i) % 19 = 0
      · have hnc : ¬ (b * period17 + i).Coprime period19 := fun h => (hc.mp h).2 h2
        rw [ite_eq_left h1, ite_eq_right hnc]; simp [h2]
      · have hyc : (b * period17 + i).Coprime period19 := hc.mpr ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_left hyc]; simp [h2]
      · have hnc : ¬ (b * period17 + i).Coprime period19 := fun h => h1 (hc.mp h).1
        rw [ite_eq_right h1, ite_eq_right hnc]; simp [h2]
      · have hnc : ¬ (b * period17 + i).Coprime period19 := fun h => h1 (hc.mp h).1
        rw [ite_eq_right h1, ite_eq_right hnc]; simp [h2]
    · have hz17 : (hit17 i).testBit j = false := by
        unfold hit17; split_ifs
        · rw [Bool.eq_false_iff]; intro h; exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
        · exact Nat.zero_testBit j
      have hz19 : (hit19 (b * period17 + i)).testBit j = false := by
        unfold hit19; split_ifs
        · rw [Bool.eq_false_iff]; intro h; exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
        · exact Nat.zero_testBit j
      simp [hz17, hz19]
  · have hhi17 : mask17.testBit t = false := by
      rw [mask17_word]; exact high_bit hit17 hv17 (Nat.le_of_not_gt small)
    have hhi19 : (word b64 period17 (fun i => hit19 (b * period17 + i))).testBit t = false :=
      high_bit (fun i => hit19 (b * period17 + i)) hv19 (Nat.le_of_not_gt small)
    simp [mask19Chunk, Nat.testBit_xor, Nat.testBit_and, hhi17, hhi19]

theorem total19_le (n : ℕ) : before19 n ≤ n := by
  unfold before19 total
  calc
    ∑ i ∈ range n, hit19 i ≤ ∑ _i ∈ range n, 1 :=
      Finset.sum_le_sum (fun i _ => by unfold hit19; split <;> decide)
    _ = n := by simp

theorem periodic19 (n : ℕ) : before19 (period19 + n) = before19 period19 + before19 n := by
  have eq (j : ℕ) : hit19 (period19 + j) = hit19 j := by
    have gc : (period19 + j).Coprime period19 ↔ j.Coprime period19 := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm period19 j, Nat.gcd_add_self_left]
    simp only [hit19, gc]
  unfold before19 total
  rw [Finset.sum_range_add]
  simp only [eq]

theorem cycles19 (k r : ℕ) : before19 (k * period19 + r) = k * before19 period19 + before19 r := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ k ih =>
    have h1 : (k + 1) * period19 + r = period19 + (k * period19 + r) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * period19) period19, Nat.add_assoc]
    rw [h1, periodic19, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm (k * before19 period19) (before19 period19), Nat.add_assoc]

theorem count19_eq (t : ℝ) : wheelCount period19 t = before19 (⌊t⌋₊ + 1) := by
  have eq : (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime period19) =
      (Finset.range (⌊t⌋₊ + 1)).filter (fun n => n.Coprime period19) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hn : n = 0
    · subst n; simp [period19, period17]
    · omega
  simp only [wheelCount, eq, Finset.card_filter, before19, total, hit19]

set_option maxRecDepth 8192 in
def check19Loop (m17 m19 top17v uW iW gW : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, c0 => c0 == slope19
  | rem + 1, b, c0 =>
    let mc := mask19Chunk m17 m19 b
    let cnt := mc % (b64 - 1)
    let pref := (cnt * top17v - mc) / (b64 - 1)
    let totW := c0 * uW + pref
    let idxW := (b * period17) * uW + iW
    let ok1 := ((gW + (50 * slope19 * idxW + 433 * period19 * uW) - 50 * period19 * totW) &&& gW) == gW
    let ok2 := ((gW + (50 * period19 * totW + 433 * period19 * uW) - 50 * slope19 * (idxW + uW)) &&& gW) == gW
    ok1 && ok2 && check19Loop m17 m19 top17v uW iW gW rem (b + 1) (c0 + cnt)

set_option maxRecDepth 8192 in
def certOK19 : Bool :=
  check19Loop mask17 mark19 (top17 period17) unitWord17 indexWord17 guard17 19 0 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert19_checked : certOK19 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem check19Loop_spec
    (hu : unitWord17 = word b64 period17 (fun _ => 1))
    (hiw : indexWord17 = word b64 period17 id)
    (hgw : guard17 = word b64 period17 (fun _ => 2 ^ 63)) :
    ∀ (rem b c0 : ℕ), b + rem = 19 → c0 = before19 (b * period17) →
      check19Loop mask17 mark19 (top17 period17) unitWord17 indexWord17 guard17 rem b c0 = true →
      before19 period19 = slope19 ∧
      ∀ q, b ≤ q → q < 19 → ∀ r < period17,
        50 * period19 * before19 (q * period17 + r + 1) ≤ 50 * slope19 * (q * period17 + r) + 433 * period19 ∧
        50 * slope19 * (q * period17 + r + 1) ≤ 50 * period19 * before19 (q * period17 + r + 1) + 433 * period19 := by
  intro rem
  induction rem with
  | zero =>
    intro b c0 hbr hc0 hchk
    have hb19 : b = 19 := by omega
    subst hb19
    simp only [check19Loop, beq_iff_eq] at hchk
    refine ⟨?_, fun q hq1 hq2 => by omega⟩
    rw [← hchk, hc0]; rfl
  | succ rem ih =>
    intro b c0 hbr hc0 hchk
    unfold check19Loop at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hok1, hok2⟩, hrest⟩ := hchk
    set f : ℕ → ℕ := fun i => hit19 (b * period17 + i)
    have hmc : mask19Chunk mask17 mark19 b = word b64 period17 f := mask19Chunk_word b
    have hcnt_le : total f period17 ≤ period17 := by
      unfold total
      calc ∑ i ∈ range period17, f i ≤ ∑ _i ∈ range period17, 1 :=
            Finset.sum_le_sum fun i _ => by dsimp [f]; unfold hit19; split <;> decide
        _ = period17 := by simp
    have hcnt_lt : total f period17 < b64 - 1 := lt_of_le_of_lt hcnt_le (by decide)
    have hcnt : mask19Chunk mask17 mark19 b % (b64 - 1) = total f period17 := by
      rw [hmc, word_mod f period17 b64 (by decide), Nat.mod_eq_of_lt hcnt_lt]
    have hbef_add : ∀ n, before19 (b * period17 + n) = c0 + total f n := fun n => by
      rw [hc0]; unfold before19 total; rw [Finset.sum_range_add]
    have hpref : (mask19Chunk mask17 mark19 b % (b64 - 1) * top17 period17 - mask19Chunk mask17 mark19 b) / (b64 - 1) =
        word b64 period17 (fun i => total f (i + 1)) := by
      rw [hcnt, top17_eq, hmc]
      exact prefixes f period17 b64 (by decide)
    have htotW : c0 * unitWord17 + (mask19Chunk mask17 mark19 b % (b64 - 1) * top17 period17 - mask19Chunk mask17 mark19 b) / (b64 - 1) =
        word b64 period17 (fun i => before19 (b * period17 + i + 1)) := by
      rw [hpref, hu, word_mul_left, word_add]
      apply word_congr; intro i _
      rw [Nat.mul_one, ← hbef_add (i + 1), Nat.add_assoc]
    have hidxW : (b * period17) * unitWord17 + indexWord17 =
        word b64 period17 (fun i => b * period17 + i) := by
      rw [hu, hiw, word_mul_left, word_add]
      apply word_congr; intro i _; simp
    have hnext_c0 : c0 + mask19Chunk mask17 mark19 b % (b64 - 1) = before19 ((b + 1) * period17) := by
      rw [hcnt, ← hbef_add period17, show (b + 1) * period17 = b * period17 + period17 by ring]
    have hih := ih (b + 1) (c0 + mask19Chunk mask17 mark19 b % (b64 - 1)) (by omega) hnext_c0 hrest
    refine ⟨hih.1, fun q hq1 hq2 r hr => ?_⟩
    by_cases hqb : q = b
    · subst hqb
      have hwf1 : 50 * period19 * (c0 * unitWord17 + (mask19Chunk mask17 mark19 q % (b64 - 1) * top17 period17 - mask19Chunk mask17 mark19 q) / (b64 - 1)) =
          word b64 period17 (fun i => 50 * period19 * before19 (q * period17 + i + 1)) := by
        rw [htotW, word_mul_left]
      have hwg1 : 50 * slope19 * ((q * period17) * unitWord17 + indexWord17) + 433 * period19 * unitWord17 =
          word b64 period17 (fun i => 50 * slope19 * (q * period17 + i) + 433 * period19 * 1) := by
        rw [hidxW, hu, word_mul_left, word_mul_left, word_add]
      have hwf2 : 50 * slope19 * ((q * period17) * unitWord17 + indexWord17 + unitWord17) =
          word b64 period17 (fun i => 50 * slope19 * (q * period17 + i + 1)) := by
        rw [hidxW, hu, word_add, word_mul_left]
      have hwg2 : 50 * period19 * (c0 * unitWord17 + (mask19Chunk mask17 mark19 q % (b64 - 1) * top17 period17 - mask19Chunk mask17 mark19 q) / (b64 - 1)) +
          433 * period19 * unitWord17 =
          word b64 period17 (fun i => 50 * period19 * before19 (q * period17 + i + 1) + 433 * period19 * 1) := by
        rw [hwf1, hu, word_mul_left, word_add]
      rw [hwf1, hwg1, hgw] at hok1
      rw [hwf2, hwg2, hgw] at hok2
      have hba : ∀ i < period17, before19 (q * period17 + i + 1) ≤ period19 := fun i hi => by
        refine (total19_le _).trans ?_
        have h1 : q * period17 + i + 1 ≤ (q + 1) * period17 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (q + 1) * period17 ≤ 19 * period17 := Nat.mul_le_mul_right period17 (by omega)
        exact h1.trans h2
      have vb1 : ∀ i < period17, 50 * period19 * before19 (q * period17 + i + 1) < 2 ^ 63 := fun i hi => by
        have := hba i hi; dsimp [period19, period17] at this ⊢; omega
      have vb2 : ∀ i < period17, 50 * slope19 * (q * period17 + i) + 433 * period19 * 1 < 2 ^ 63 := fun i hi => by
        dsimp [period19, slope19, period17, slope17] at hi ⊢; omega
      have vb3 : ∀ i < period17, 50 * slope19 * (q * period17 + i + 1) < 2 ^ 63 := fun i hi => by
        dsimp [period19, slope19, period17, slope17] at hi ⊢; omega
      have vb4 : ∀ i < period17, 50 * period19 * before19 (q * period17 + i + 1) + 433 * period19 * 1 < 2 ^ 63 := fun i hi => by
        have := hba i hi; dsimp [period19, period17] at this ⊢; omega
      have low := all_le 63 period17 b64 rfl (fun i => 50 * period19 * before19 (q * period17 + i + 1))
        (fun i => 50 * slope19 * (q * period17 + i) + 433 * period19 * 1) vb1 vb2 hok1 r hr
      have high := all_le 63 period17 b64 rfl (fun i => 50 * slope19 * (q * period17 + i + 1))
        (fun i => 50 * period19 * before19 (q * period17 + i + 1) + 433 * period19 * 1) vb3 vb4 hok2 r hr
      exact ⟨by simpa only [Nat.mul_one] using low, by simpa only [Nat.mul_one] using high⟩
    · exact hih.2 q (by omega) hq2 r hr

set_option maxRecDepth 8192 in
theorem bound_19 (t : ℝ) (ht : 0 ≤ t) :
    |(wheelCount period19 t : ℝ) - ((slope19 : ℝ) / period19) * t| ≤ (433 : ℝ) / 50 := by
  have hu : unitWord17 = word b64 period17 (fun _ => 1) := by
    unfold unitWord17; rw [top17_eq]; exact ones period17 b64 (by decide)
  have hiw : indexWord17 = word b64 period17 id := by
    unfold indexWord17 unitWord17; rw [top17_eq]; exact indices period17 b64 (by decide)
  have hgw : guard17 = word b64 period17 (fun _ => 2 ^ 63) := by
    unfold guard17; rw [mul_comm, hu, word_mul_left]; simp
  have hspec := check19Loop_spec hu hiw hgw 19 0 0 rfl (by simp [before19, total]) cert19_checked
  let m := ⌊t⌋₊
  let k := m / period19
  let rem := m % period19
  let q := rem / period17
  let r := rem % period17
  have hm : k * period19 + rem = m := Nat.div_add_mod' m period19
  have hremlt : rem < period19 := Nat.mod_lt _ (by decide)
  have hqr : q * period17 + r = rem := Nat.div_add_mod' rem period17
  have hqlt : q < 19 := (Nat.div_lt_iff_lt_mul (by decide : 0 < period17)).2 (by simpa [period19, mul_comm] using hremlt)
  have hrlt : r < period17 := Nat.mod_lt _ (by decide)
  have hbd := hspec.2 q (Nat.zero_le _) hqlt r hrlt
  have he : before19 (m + 1) = k * slope19 + before19 (q * period17 + r + 1) := by
    rw [← hm, ← hqr, Nat.add_assoc, cycles19, hspec.1]
  have b1_nat : 50 * period19 * before19 (m + 1) ≤ 50 * slope19 * m + 433 * period19 := by
    rw [he, ← hm, ← hqr]; nlinarith only [hbd.1]
  have b2_nat : 50 * slope19 * (m + 1) ≤ 50 * period19 * before19 (m + 1) + 433 * period19 := by
    rw [he, ← hm, ← hqr]; nlinarith only [hbd.2]
  have b1 : (50 : ℝ) * (period19 : ℝ) * (before19 (m + 1) : ℝ) ≤ 50 * (slope19 : ℝ) * m + 433 * period19 := by
    exact_mod_cast b1_nat
  have b2 : (50 : ℝ) * (slope19 : ℝ) * ((m : ℝ) + 1) ≤ 50 * (period19 : ℝ) * (before19 (m + 1) : ℝ) + 433 * period19 := by
    exact_mod_cast b2_nat
  have tm : (m : ℝ) ≤ t := Nat.floor_le ht
  have mt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hper : (0 : ℝ) < period19 := by norm_num [period19, period17]
  have hsl : (0 : ℝ) ≤ slope19 := by norm_num [slope19, slope17]
  rw [count19_eq]
  apply abs_le.mpr
  constructor
  · have hstep : (50 : ℝ) * (slope19 : ℝ) * t ≤ 50 * (period19 : ℝ) * (before19 (m + 1) : ℝ) + 433 * period19 := by
      nlinarith only [b2, mt, hsl]
    have hdiv : ((slope19 : ℝ) / period19) * t - (433 : ℝ) / 50 ≤ (before19 (m + 1) : ℝ) := by
      rw [sub_le_iff_le_add]
      have : (50 : ℝ) * (period19 : ℝ) * (((slope19 : ℝ) / period19) * t) ≤
          (50 : ℝ) * (period19 : ℝ) * ((before19 (m + 1) : ℝ) + 433 / 50) := by
        have e1 : (50 : ℝ) * (period19 : ℝ) * (((slope19 : ℝ) / period19) * t) = 50 * (slope19 : ℝ) * t := by
          field_simp [hper.ne']
        have e2 : (50 : ℝ) * (period19 : ℝ) * ((before19 (m + 1) : ℝ) + 433 / 50) =
            50 * (period19 : ℝ) * (before19 (m + 1) : ℝ) + 433 * period19 := by ring
        linarith only [hstep, e1, e2]
      nlinarith only [this, hper]
    linarith only [hdiv]
  · have hstep : (50 : ℝ) * (period19 : ℝ) * (before19 (m + 1) : ℝ) ≤ 50 * (slope19 : ℝ) * t + 433 * period19 := by
      nlinarith only [b1, tm, hsl]
    have : (50 : ℝ) * (period19 : ℝ) * ((before19 (m + 1) : ℝ) - ((slope19 : ℝ) / period19) * t) ≤
        (50 : ℝ) * (period19 : ℝ) * (433 / 50) := by
      have e1 : (50 : ℝ) * (period19 : ℝ) * ((before19 (m + 1) : ℝ) - ((slope19 : ℝ) / period19) * t) =
          50 * (period19 : ℝ) * (before19 (m + 1) : ℝ) - 50 * (slope19 : ℝ) * t := by
        field_simp [hper.ne']
      linarith only [hstep, e1]
    nlinarith only [this, hper]

def points (w : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w)

theorem mem_points {w n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points w t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  constructor
  · rintro ⟨⟨hl, hu⟩, hc⟩; exact ⟨hl, hu, hc⟩
  · rintro ⟨hl, hu, hc⟩; exact ⟨⟨hl, hu⟩, hc⟩

theorem wheelCount_split {w p : ℕ} (hp : p.Prime) (hc : p.Coprime w) {t : ℝ} (ht : 0 ≤ t) :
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
    exact_mod_cast wheelCount_split hp hc ht
  have den : density * (1 - 1 / (p : ℝ)) * t = density * t - density * (t / p) := by ring
  rw [den]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩

theorem wheel37_error : ErrorBound wheel alpha37 err37 := by
  have h19 : ErrorBound period19 ((slope19 : ℝ) / period19) ((433 : ℝ) / 50) := bound_19
  have h23 := lift (p := 23) (by decide) (by decide) h19
  have h29 := lift (p := 29) (by decide) (by decide) h23
  have h31 := lift (p := 31) (by decide) (by decide) h29
  have h37 := lift (p := 37) (by decide) (by decide) h31
  convert h37 using 1 <;> norm_num [wheel, alpha37, err37, period19, slope19, period17, slope17]

def smallRoughPrimes : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def roughMu (d : ℕ) : ℤ :=
  if d = 0 ∨ ¬ d.Coprime wheel then 0
  else if d = 1 then 1
  else match smallRoughPrimes.find? (fun p => decide (p ∣ d)) with
    | none => -1
    | some p => if d = p then -1 else if p ^ 2 ∣ d then 0 else 1

theorem small_prime_cases :
    ∀ m : Fin 97, m.val.Prime → m.val ∣ wheel ∨ m.val ∈ smallRoughPrimes := by
  decide +kernel

theorem smallRoughPrimes_prime : ∀ p ∈ smallRoughPrimes, p.Prime := by
  have h : smallRoughPrimes.all (fun p => decide p.Prime) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem smallRoughPrimes_ge41 : ∀ p ∈ smallRoughPrimes, 41 ≤ p := by
  have h : smallRoughPrimes.all (fun p => decide (41 ≤ p)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem prime_lt_41_dvd_wheel : ∀ p : Fin 41, p.val.Prime → p.val ∣ wheel := by
  decide +kernel

theorem coprime_wheel_minFac_ge41 {n : ℕ} (hn : 1 < n) (hc : n.Coprime wheel) :
    41 ≤ n.minFac := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  by_contra hlt
  have hdvdw : n.minFac ∣ wheel := prime_lt_41_dvd_wheel ⟨n.minFac, by omega⟩ hp
  have hdvdg : n.minFac ∣ Nat.gcd n wheel := Nat.dvd_gcd (Nat.minFac_dvd n) hdvdw
  rw [hc.gcd_eq_one] at hdvdg
  exact hp.not_dvd_one hdvdg

theorem rough_prime_of_lt_1681 {q : ℕ} (hq1 : 1 < q) (hq : q < 1681)
    (hc : q.Coprime wheel) : q.Prime := by
  by_contra hnp
  have hm := coprime_wheel_minFac_ge41 hq1 hc
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have : 41 * 41 ≤ q := by nlinarith
  omega

theorem roughMu_eq {d : ℕ} (hd : d ≤ DMax) :
    roughMu d = if d.Coprime wheel then (ArithmeticFunction.moebius d : ℤ) else 0 := by
  have hd9314 : d ≤ 9314 := by dsimp [DMax] at hd; omega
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
        have hlt97 : d.minFac < 97 := by nlinarith
        rcases small_prime_cases ⟨d.minFac, hlt97⟩ hmf with hdw | hmem
        · have hdvdg : d.minFac ∣ Nat.gcd d wheel := Nat.dvd_gcd (Nat.minFac_dvd d) hdw
          rw [hc.gcd_eq_one] at hdvdg
          exact hmf.not_dvd_one hdvdg
        · exact hnone d.minFac hmem (Nat.minFac_dvd d)
      exact (ArithmeticFunction.moebius_apply_prime hprime).symm
    | some p =>
      have hp_mem : p ∈ smallRoughPrimes := List.mem_of_find?_eq_some hfind
      have hp_prime : p.Prime := smallRoughPrimes_prime p hp_mem
      have hp_ge : 41 ≤ p := smallRoughPrimes_ge41 p hp_mem
      have hp_dvd : p ∣ d := of_decide_eq_true (List.find?_some (p := fun q => decide (q ∣ d)) hfind)
      by_cases hdp : d = p
      · subst hdp
        simp only [↓reduceIte]
        simpa using (ArithmeticFunction.moebius_apply_prime hp_prime).symm
      · simp only [hdp, ↓reduceIte]
        obtain ⟨q, hqeq⟩ := hp_dvd
        have hq1 : 1 < q := by
          rcases q with _ | _ | q'
          · simp at hqeq; omega
          · simp at hqeq; exact absurd hqeq hdp
          · omega
        have hq_cop : q.Coprime wheel := by
          rw [hqeq, Nat.coprime_mul_iff_left] at hc
          exact hc.2
        have hq_lt : q < 1681 := by nlinarith
        have hq_prime : q.Prime := rough_prime_of_lt_1681 hq1 hq_lt hq_cop
        by_cases hsq : p ^ 2 ∣ d
        · simp only [hsq, ↓reduceIte]
          have hnsq : ¬ Squarefree d := by
            intro hs
            exact hp_prime.ne_one (Nat.isUnit_iff.mp (hs p (by simpa [pow_two] using hsq)))
          simpa using (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq).symm
        · simp only [hsq, ↓reduceIte]
          have hne : p ≠ q := by
            intro heq; subst heq; exact hsq ⟨1, by rw [hqeq, pow_two]; ring⟩
          have hcop_pq : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hne
          rw [hqeq, ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
            ArithmeticFunction.isMultiplicative_moebius hcop_pq,
            ArithmeticFunction.moebius_apply_prime hp_prime,
            ArithmeticFunction.moebius_apply_prime hq_prime]
          norm_num
  · simp [hc]

def Q64 : ℕ := 2 ^ 64

def atanhLoop (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, j, u, acc =>
      let acc' := acc + u / (2 * j + 1)
      let u' := (u * p ^ 2) / (q ^ 2)
      atanhLoop p q k (j + 1) u' acc'

def atanh64 (p q : ℕ) : ℕ :=
  if q = 0 then 0 else atanhLoop p q 18 0 ((2 * Q64 * p) / q) 0

def log2Lo56 : ℕ := atanh64 1 3 >>> 8
def log2Hi56 : ℕ := ((atanh64 1 3 + 40) >>> 8) + 1

def logNatBounds56 (n : ℕ) : ℕ × ℕ :=
  if n ≤ 1 then (0, 0)
  else
    let k := Nat.log 2 n
    let pow2 := (1 : ℕ) <<< k
    let p := n - pow2
    let q := n + pow2
    let s := atanh64 p q
    (k * log2Lo56 + (s >>> 8), k * log2Hi56 + ((s + 40) >>> 8) + 1)

theorem hasDerivAt_log_atanh {t : ℝ} (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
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

theorem hasDerivAt_poly_atanh (N : ℕ) (t : ℝ) :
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

theorem atanh_deriv_lower (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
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

theorem atanh_deriv_upper (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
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

theorem nat_div_lower {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) (b := b) hb
    linarith
  have hltR : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
  exact hltR

theorem atanhLoop_bounds {p q : ℕ} (hq : 0 < q) (h3p : 3 * p ≤ q) :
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
    let u' := (u * p ^ 2) / (q ^ 2)
    have hy2 : ((u * p ^ 2 : ℕ) : ℝ) / ((q ^ 2 : ℕ) : ℝ) = (u : ℝ) * y ^ 2 := by
      dsimp [y]; push_cast; ring
    have hpow : y ^ (2 * (j + 1) + 1) = y ^ (2 * j + 1) * y ^ 2 := by ring
    have hy2nn : 0 ≤ y ^ 2 := by positivity
    have hu'_hi : (u' : ℝ) ≤ 2 * (Q64 : ℝ) * y ^ (2 * (j + 1) + 1) := by
      have hdiv : (u' : ℝ) ≤ ((u * p ^ 2 : ℕ) : ℝ) / ((q ^ 2 : ℕ) : ℝ) := by
        dsimp [u']; exact Nat.cast_div_le
      rw [hpow]
      nlinarith [hdiv, hy2, hhi, hy2nn]
    have hu'_lo : 2 * (Q64 : ℝ) * y ^ (2 * (j + 1) + 1) - ((j + 2 : ℕ) : ℝ) ≤ (u' : ℝ) := by
      have hdiv : ((u * p ^ 2 : ℕ) : ℝ) / ((q ^ 2 : ℕ) : ℝ) - 1 < (u' : ℝ) :=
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

theorem shift8_bounds (s : ℕ) (x : ℝ) (hlo : (s : ℝ) ≤ (Q64 : ℝ) * x)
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

theorem logB_bounds56 :
    ((30 * log2Lo56 : ℕ) : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧
    (Q56 : ℝ) * Real.log (B : ℝ) ≤ ((30 * log2Hi56 : ℕ) : ℝ) := by
  have h2 := log2_bounds56
  have hB : Real.log (B : ℝ) = 30 * Real.log 2 := by
    have : (B : ℝ) = (2 : ℝ) ^ (30 : ℕ) := by norm_num [B]
    rw [this, Real.log_pow]; norm_num
  rw [hB, Nat.cast_mul, Nat.cast_mul]
  have : ((30 : ℕ) : ℝ) = 30 := by norm_num
  rw [this]
  constructor <;> linarith [h2.1, h2.2]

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

theorem le_cdiv_real {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  unfold cdiv
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv; omega
  exact_mod_cast h

def H_real (mu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (mu d : ℝ) / (d : ℝ)
def M_real (mu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (mu d : ℝ)
def L_real (mu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, (mu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))
def A_real (mu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, |(mu d : ℝ)|
def AL_real (mu : ℕ → ℤ) (D0 : ℕ) : ℝ := ∑ d ∈ Icc 1 D0, |(mu d : ℝ)| * Real.log (d : ℝ)

structure MobState where
  D : ℕ
  H_lo : ℕ
  H_hi : ℕ
  M_int : ℤ
  L_lo : ℤ
  L_hi : ℤ
  A_int : ℕ
  AL_lo : ℕ

def MobState.Valid (mu : ℕ → ℤ) (st : MobState) : Prop :=
  st.D ≤ DMax ∧
  (st.H_lo : ℝ) / (Q56 : ℝ) ≤ H_real mu st.D ∧
  H_real mu st.D ≤ (st.H_hi : ℝ) / (Q56 : ℝ) ∧
  M_real mu st.D = (st.M_int : ℝ) ∧
  (st.L_lo : ℝ) / (Q56 : ℝ) ≤ L_real mu st.D ∧
  L_real mu st.D ≤ (st.L_hi : ℝ) / (Q56 : ℝ) ∧
  A_real mu st.D = (st.A_int : ℝ) ∧
  (st.AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_real mu st.D

end T784G4.Stage3.WheelLarge30

end
