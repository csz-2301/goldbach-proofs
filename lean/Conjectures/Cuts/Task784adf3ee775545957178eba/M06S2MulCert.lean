import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M05S1SwarSound

namespace T784G4.Stage2.MulCert
open Finset

def word (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * b ^ i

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

theorem bit_word {w n : ℕ} {h : ℕ → ℕ} (hv : ∀ i < n, h i < 2 ^ w)
    {i : ℕ} (hi : i < n) {j : ℕ} (hj : j < w) :
    (word (2 ^ w) n h).testBit (w * i + j) = (h i).testBit j := by
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word w n h hv hi)
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at e
  rw [← e, add_comm]

theorem word_congr (b n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp only [word, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem word_mul_right (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp only [word, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem word_zero (b n : ℕ) {f : ℕ → ℕ} (h : ∀ i < n, f i = 0) : word b n f = 0 := by
  unfold word
  exact Finset.sum_eq_zero (fun i hi => by rw [h i (mem_range.mp hi), zero_mul])

theorem word_extend (b n e : ℕ) (f : ℕ → ℕ) (h : ∀ i, n ≤ i → i < n + e → f i = 0) :
    word b (n + e) f = word b n f := by
  rw [word_split, word_zero b e (fun j hj => h (n + j) (by omega) (by omega)), mul_zero, add_zero]

theorem word_pad (b m n : ℕ) (f : ℕ → ℕ) (hm : m ≤ n) :
    word b m f = word b n (fun i => if i < m then f i else 0) := by
  rw [show n = m + (n - m) by omega,
    word_extend b m (n - m) _ (fun i hi _ => ite_eq_right (by omega))]
  exact word_congr b m (fun i hi => (ite_eq_left hi).symm)

theorem word_lt (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    word (2 ^ w) n f < 2 ^ (w * n) := by
  rw [pow_mul]
  exact word_bound _ _ _ (Nat.two_pow_pos w) hf

theorem word_shr (w n s : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (hs : s ≤ n) :
    word (2 ^ w) n f >>> (w * s) = word (2 ^ w) (n - s) (fun j => f (s + j)) := by
  have low := word_lt w s f (fun i hi => hf i (by omega))
  rw [Nat.shiftRight_eq_div_pow, show n = s + (n - s) by omega, word_split, ← pow_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, zero_add,
    show s + (n - s) - s = n - s by omega]

theorem word_mod (w n t : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : t ≤ n) :
    word (2 ^ w) n f % 2 ^ (w * t) = word (2 ^ w) t f := by
  rw [show n = t + (n - t) by omega, word_split, ← pow_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (word_lt w t f (fun i hi => hf i (by omega)))]

theorem regroup (w t B : ℕ) (e : ℕ → ℕ → ℕ) :
    word (2 ^ w) (t * B) (fun L => e (L % t) (L / t)) =
      word (2 ^ (w * t)) B (fun b => word (2 ^ w) t (fun r => e r b)) := by
  induction B with
  | zero => simp [word]
  | succ B ih =>
    have e1 : word (2 ^ (w * t)) (B + 1) (fun b => word (2 ^ w) t (fun r => e r b)) =
        word (2 ^ (w * t)) B (fun b => word (2 ^ w) t (fun r => e r b)) +
          (2 ^ (w * t)) ^ B * word (2 ^ w) t (fun r => e r B) := by
      rw [word_split]
      simp [word]
    rw [Nat.mul_succ, word_split, ih, e1]
    congr 1
    congr 1
    · rw [← pow_mul, ← pow_mul]
      ring_nf
    · apply word_congr
      intro r hr
      have h1 : (t * B + r) % t = r := by
        rw [show t * B + r = r + t * B by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have h2 : (t * B + r) / t = B := by
        rw [show t * B + r = r + t * B by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, zero_add]
      simp only [h1, h2]

open Polynomial in
noncomputable def wpoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range n, C (f i) * X ^ i

open Polynomial in
theorem eval_wpoly (b n : ℕ) (f : ℕ → ℕ) : (wpoly n f).eval b = word b n f := by
  simp only [wpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, word]

open Polynomial in
theorem coeff_wpoly (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (wpoly n f).coeff i = if i < n then f i else 0 := by
  simp only [wpoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range n) i f]
  simp only [mem_range]

open Polynomial in
theorem natDegree_wpoly (n : ℕ) (f : ℕ → ℕ) : (wpoly n f).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

def conv (f g : ℕ → ℕ) (n m L : ℕ) : ℕ :=
  ∑ x ∈ antidiagonal L, (if x.1 < n then f x.1 else 0) * (if x.2 < m then g x.2 else 0)

theorem conv_high (f g : ℕ → ℕ) (n m L : ℕ) (h : n + m ≤ L + 1) : conv f g n m L = 0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro x hx
  have := mem_antidiagonal.mp hx
  by_cases a : x.1 < n
  · rw [ite_eq_left a, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right a, zero_mul]

theorem conv_eq_range (f g : ℕ → ℕ) (n m L : ℕ) :
    conv f g n m L =
      ∑ i ∈ range (L + 1), (if i < n then f i else 0) * (if L - i < m then g (L - i) else 0) := by
  unfold conv
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (if a < n then f a else 0) * (if b < m then g b else 0)) L

theorem conv_symm (f g : ℕ → ℕ) (n m L : ℕ) : conv f g n m L = conv g f m n L := by
  rw [conv_eq_range, conv_eq_range,
    ← Finset.sum_range_reflect
      (fun i => (if i < m then g i else 0) * (if L - i < n then f (L - i) else 0)) (L + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show L + 1 - 1 - i = L - i by omega, show L - (L - i) = i by omega, mul_comm]

open Polynomial in
theorem word_mul (b n m : ℕ) (f g : ℕ → ℕ) :
    word b n f * word b m g = word b (n + m) (conv f g n m) := by
  rw [← eval_wpoly, ← eval_wpoly, ← eval_mul]
  have deg : (wpoly n f * wpoly m g).natDegree < n + m + 1 :=
    (natDegree_mul_le).trans_lt (by have := natDegree_wpoly n f; have := natDegree_wpoly m g; omega)
  rw [eval_eq_sum_range' deg, ← word_extend b (n + m) 1 (conv f g n m)
    (fun i h1 h2 => conv_high f g n m i (by omega))]
  unfold word
  refine Finset.sum_congr rfl (fun L _ => ?_)
  rw [coeff_mul]
  simp only [coeff_wpoly, conv]

def rep (L G v : ℕ) : ℕ := ((1 <<< (L * G)) - 1) / ((1 <<< L) - 1) * v

theorem geometric (b n : ℕ) (_hb : 1 < b) :
    (b - 1) * word b n (fun _ => 1) + 1 = b ^ n := by
  have bpos : b - 1 + 1 = b := by omega
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word, sum_range_succ, one_mul, pow_succ] at *
    have e := congrArg (fun z => z * b ^ n) bpos
    nlinarith only [ih, e]

theorem rep_eq (L G v : ℕ) (hL : 0 < L) : rep L G v = word (2 ^ L) G (fun _ => v) := by
  have q : 1 < 2 ^ L := Nat.one_lt_two_pow hL.ne'
  have eq := geometric (2 ^ L) G q
  have form : 2 ^ (L * G) - 1 = (2 ^ L - 1) * word (2 ^ L) G (fun _ => 1) := by
    rw [pow_mul, ← eq]
    omega
  rw [rep, Nat.one_shiftLeft, Nat.one_shiftLeft, form, Nat.mul_div_right _ (by omega)]
  simp only [word, Finset.sum_mul, one_mul]
  apply sum_congr rfl
  intro j _
  exact mul_comm ..

theorem rep_bit (L G v bl j : ℕ) (hL : 0 < L) (hv : v < 2 ^ L) (hb : bl < G) (hj : j < L) :
    (rep L G v).testBit (L * bl + j) = v.testBit j := by
  rw [rep_eq L G v hL]
  have e := congrArg (fun z : ℕ => z.testBit j) (lane_word L G (fun _ => v) (fun _ _ => hv) hb)
  simpa [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj] using e

def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i
def moment (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, i * f i

theorem lifted_pow (b i : ℕ) : ∃ z : ℕ, (b + 1) ^ i = 1 + b * i + b * b * z := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨z, e⟩ := ih
    exact ⟨i + (b + 1) * z, by rw [pow_succ, e]; ring⟩

theorem lifted_word (b n : ℕ) (f : ℕ → ℕ) :
    ∃ z : ℕ, word (b + 1) n f = total f n + b * (moment f n + b * z) := by
  induction n with
  | zero => exact ⟨0, by simp [word, total, moment]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨z, hz⟩ := lifted_pow b n
    refine ⟨s + f n * z, ?_⟩
    have step : word (b + 1) (n + 1) f = word (b + 1) n f + f n * (b + 1) ^ n :=
      Finset.sum_range_succ ..
    have sc : total f (n + 1) = total f n + f n := Finset.sum_range_succ ..
    have sm : moment f (n + 1) = moment f n + n * f n := Finset.sum_range_succ ..
    rw [step, sc, sm, hs, hz]
    ring

theorem recover_shift (w n : ℕ) (f : ℕ → ℕ) (c : total f n < 2 ^ w - 1)
    (m : moment f n < 2 ^ w - 1) :
    word (2 ^ w) n f % ((1 <<< w) - 1) = total f n ∧
      word (2 ^ w) n f / ((1 <<< w) - 1) % ((1 <<< w) - 1) = moment f n := by
  rw [Nat.one_shiftLeft]
  have pos : 0 < 2 ^ w - 1 := Nat.zero_lt_of_lt c
  have step : 2 ^ w - 1 + 1 = 2 ^ w := by
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  obtain ⟨z, e⟩ := lifted_word (2 ^ w - 1) n f
  rw [step] at e
  rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt c,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt m]
  trivial

def rep2T : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | step, k + 1, acc => rep2T (Nat.shiftLeft step 1) k (Nat.lor acc (Nat.shiftLeft acc step))

def mkMasks (S w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, logG =>
    let k := Nat.mul w (Nat.shiftLeft 1 d)
    let L := Nat.shiftLeft S (Nat.add d 1)
    rep2T L logG (Nat.sub (Nat.shiftLeft 1 k) 1) :: mkMasks S w d (Nat.add logG 1)

inductive HStep where
  | mul (mult mask : ℕ)
  | bin (sh mask : ℕ)

inductive CHStep where
  | mul (mult rsh mask : ℕ)
  | bin (sh mask : ℕ)

def expandR : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (mult, mask) :: ms, x => expandR ms (Nat.land (Nat.mul x mult) mask)

def expandM (S w : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | 0, _, x => x
  | d + 1, m :: ms, x =>
    let h := Nat.shiftLeft 1 d
    let lo := Nat.land x m
    expandM S w d ms (Nat.lor lo (Nat.shiftLeft (Nat.sub x lo) (Nat.mul (Nat.sub S w) h)))

def compactM (S w : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | 0, _, x => x
  | d + 1, m :: ms, x =>
    let y := compactM S w d ms x
    let h := Nat.shiftLeft 1 d
    let lo := Nat.land y m
    Nat.lor lo (Nat.shiftRight (Nat.sub y lo) (Nat.mul (Nat.sub S w) h))

theorem rep2T_eq : ∀ (k step acc : ℕ), 0 < step → acc < 2 ^ step →
    rep2T step k acc = word (2 ^ step) (2 ^ k) (fun _ => acc)
  | 0, step, acc, _, _ => by
    simp [rep2T, word]
  | k + 1, step, acc, hstep, hacc => by
    have hstep2 : 0 < Nat.shiftLeft step 1 := by
      change 0 < step <<< 1
      rw [Nat.shiftLeft_eq, pow_one]
      omega
    have hpair_lt : Nat.lor acc (acc <<< step) < 2 ^ (step <<< 1) := by
      rw [Nat.shiftLeft_eq step 1, pow_one, show step * 2 = step + step by ring]
      apply Nat.or_lt_two_pow
      · exact hacc.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      · rw [pow_add, Nat.shiftLeft_eq]
        exact Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos step)
    have hpair_eq : Nat.lor acc (acc <<< step) = word (2 ^ step) 2 (fun _ => acc) := by
      change acc ||| (acc <<< step) = _
      have hdisj : acc + (acc <<< step) = acc ||| (acc <<< step) := by
        apply Nat.eq_of_testBit_eq
        intro p
        by_cases hp : p < step
        · have hb : (acc <<< step).testBit p = false := by
            rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
          have hmod : (acc + 2 ^ step * acc) % 2 ^ step = acc := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc]
          have hadd : (acc + (acc <<< step)).testBit p = acc.testBit p := by
            rw [Nat.shiftLeft_eq, mul_comm]
            have t1 := congrArg (fun z : ℕ => z.testBit p) hmod
            rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and] at t1
            exact t1
          rw [hadd, Nat.testBit_or, hb, Bool.or_false]
        · have hge : step ≤ p := by omega
          have ha : acc.testBit p = false :=
            Nat.testBit_lt_two_pow (hacc.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
          have hsh : acc + (acc <<< step) = acc + 2 ^ step * acc := by
            rw [Nat.shiftLeft_eq, mul_comm]
          have hdiv : (acc + 2 ^ step * acc) / 2 ^ step = acc := by
            rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos step), Nat.div_eq_of_lt hacc, add_zero]
          have hmul : (acc + 2 ^ step * acc).testBit p = (acc <<< step).testBit p := by
            rw [Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and]
            have hp_eq : p = (p - step) + step := by omega
            conv_lhs => rw [hp_eq, ← Nat.testBit_div_two_pow, hdiv]
          rw [hsh, hmul, Nat.testBit_or, ha, Bool.false_or]
      rw [← hdisj, Nat.shiftLeft_eq]
      simp [word, Finset.sum_range_succ]
    change rep2T (step <<< 1) k (Nat.lor acc (acc <<< step)) = _
    rw [rep2T_eq k (step <<< 1) (Nat.lor acc (acc <<< step)) hstep2 hpair_lt]
    rw [hpair_eq, Nat.shiftLeft_eq step 1, pow_one]
    have hreg := regroup step 2 (2 ^ k) (fun _ _ => acc)
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']] at hreg
    exact hreg.symm

theorem rep2T_eq_rep (k step v : ℕ) (hstep : 0 < step) (hv : v < 2 ^ step) :
    rep2T step k v = rep step (2 ^ k) v := by
  rw [rep2T_eq k step v hstep hv, rep_eq step (2 ^ k) v hstep]

theorem testBit_add_pow2_mul_lt {a b k j : ℕ} (ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k * b).testBit j = a.testBit j := by
  have hmod : (a + 2 ^ k * b) % 2 ^ k = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have e := congrArg (fun z : ℕ => z.testBit j) hmod
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] at e
  exact e

theorem testBit_add_pow2_mul_ge {a b k j : ℕ} (ha : a < 2 ^ k) (hj : k ≤ j) :
    (a + 2 ^ k * b).testBit j = b.testBit (j - k) := by
  have hdiv : (a + 2 ^ k * b) / 2 ^ k = b := by
    rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, add_zero]
  have hp : j = (j - k) + k := by omega
  conv_lhs => rw [hp, ← Nat.testBit_div_two_pow, hdiv]

theorem word_and_rep_mask (L K M G : ℕ) (hKM : K ≤ M) (hML : M ≤ L) (hL : 0 < L)
    (a b : ℕ → ℕ) (ha : ∀ g < G, a g < 2 ^ K) (hs : ∀ g < G, 2 ^ M * b g < 2 ^ L) :
    word (2 ^ L) G (fun g => a g + 2 ^ M * b g) &&& rep L G (2 ^ K - 1) = word (2 ^ L) G a := by
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hm_lt : 2 ^ K - 1 < 2 ^ L := by
    have : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (hKM.trans hML)
    omega
  have haM : ∀ g < G, a g < 2 ^ M := fun g hg =>
    (ha g hg).trans_le (Nat.pow_le_pow_right (by norm_num) hKM)
  have haL : ∀ g < G, a g < 2 ^ L := fun g hg =>
    (haM g hg).trans_le (Nat.pow_le_pow_right (by norm_num) hML)
  have hsumL : ∀ g < G, a g + 2 ^ M * b g < 2 ^ L := by
    intro g hg
    have hag := haM g hg
    have hdiv := hs g hg
    have hpow : 2 ^ L = 2 ^ M * 2 ^ (L - M) := by rw [← pow_add, Nat.add_sub_cancel' hML]
    rw [hpow] at hdiv ⊢
    have hblt : b g < 2 ^ (L - M) := Nat.lt_of_mul_lt_mul_left hdiv
    calc
      a g + 2 ^ M * b g < 2 ^ M + 2 ^ M * b g := by omega
      _ = 2 ^ M * (b g + 1) := by ring
      _ ≤ 2 ^ M * 2 ^ (L - M) := Nat.mul_le_mul_left _ hblt
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < L * G
  · let g := p / L
    let r := p % L
    have hg : g < G := Nat.div_lt_of_lt_mul (by omega)
    have hr : r < L := Nat.mod_lt p hL
    have hp_eq : p = L * g + r := (Nat.div_add_mod p L).symm
    rw [hp_eq, Nat.testBit_and, bit_word hsumL hg hr, rep_bit L G _ g r hL hm_lt hg hr,
      bit_word haL hg hr, Nat.testBit_two_pow_sub_one]
    by_cases hrK : r < K
    · simp only [hrK, decide_true, Bool.and_true]
      exact testBit_add_pow2_mul_lt (haM g hg) (hrK.trans_le hKM)
    · simp only [hrK, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((ha g hg).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · have hbig : 2 ^ (L * G) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hrep_lt : rep L G (2 ^ K - 1) < 2 ^ (L * G) := by
      rw [rep_eq L G _ hL]
      exact word_lt L G _ (fun _ _ => hm_lt)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (hrep_lt.trans_le hbig), Bool.and_false,
      Nat.testBit_lt_two_pow ((word_lt L G a haL).trans_le hbig)]

theorem word_or_disjoint_hi (L K G : ℕ) (hK : K ≤ L) (hL : 0 < L)
    (a b : ℕ → ℕ) (ha : ∀ g < G, a g < 2 ^ K) (hs : ∀ g < G, 2 ^ K * b g < 2 ^ L) :
    word (2 ^ L) G a ||| word (2 ^ L) G (fun g => 2 ^ K * b g) =
      word (2 ^ L) G (fun g => a g + 2 ^ K * b g) := by
  have haL : ∀ g < G, a g < 2 ^ L := fun g hg =>
    (ha g hg).trans_le (Nat.pow_le_pow_right (by norm_num) hK)
  have hsumL : ∀ g < G, a g + 2 ^ K * b g < 2 ^ L := by
    intro g hg
    have hag := ha g hg
    have hpow : 2 ^ L = 2 ^ K * 2 ^ (L - K) := by rw [← pow_add, Nat.add_sub_cancel' hK]
    have hdiv := hs g hg
    rw [hpow] at hdiv ⊢
    have hblt : b g < 2 ^ (L - K) := Nat.lt_of_mul_lt_mul_left hdiv
    calc
      a g + 2 ^ K * b g < 2 ^ K + 2 ^ K * b g := by omega
      _ = 2 ^ K * (b g + 1) := by ring
      _ ≤ 2 ^ K * 2 ^ (L - K) := Nat.mul_le_mul_left _ hblt
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < L * G
  · let g := p / L
    let r := p % L
    have hg : g < G := Nat.div_lt_of_lt_mul (by omega)
    have hr : r < L := Nat.mod_lt p hL
    have hp_eq : p = L * g + r := (Nat.div_add_mod p L).symm
    rw [hp_eq, Nat.testBit_or, bit_word haL hg hr, bit_word hs hg hr, bit_word hsumL hg hr]
    by_cases hrK : r < K
    · have hza : (2 ^ K * b g).testBit r = false := by
        have h0 : (0 + 2 ^ K * b g).testBit r = (0 : ℕ).testBit r :=
          testBit_add_pow2_mul_lt (j := r) (Nat.two_pow_pos K) hrK
        simpa using h0
      rw [hza, Bool.or_false, testBit_add_pow2_mul_lt (j := r) (ha g hg) hrK]
    · have ha0 : (a g).testBit r = false :=
        Nat.testBit_lt_two_pow ((ha g hg).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hb0 : (2 ^ K * b g).testBit r = (b g).testBit (r - K) := by
        have h0 := testBit_add_pow2_mul_ge (a := 0) (b := b g) (j := r) (Nat.two_pow_pos K) (by omega)
        simpa using h0
      rw [ha0, Bool.false_or, hb0, testBit_add_pow2_mul_ge (j := r) (ha g hg) (by omega)]
  · have hbig : 2 ^ (L * G) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_or,
      Nat.testBit_lt_two_pow ((word_lt L G a haL).trans_le hbig),
      Nat.testBit_lt_two_pow ((word_lt L G (fun g => 2 ^ K * b g) hs).trans_le hbig),
      Bool.false_or,
      Nat.testBit_lt_two_pow ((word_lt L G (fun g => a g + 2 ^ K * b g) hsumL).trans_le hbig)]

def blockPack (w d : ℕ) (f : ℕ → ℕ) (g : ℕ) : ℕ :=
  word (2 ^ w) (2 ^ d) (fun i => f (g * 2 ^ d + i))

theorem blockPack_succ (w d : ℕ) (f : ℕ → ℕ) (g : ℕ) :
    blockPack w (d + 1) f g =
      blockPack w d f (2 * g) + 2 ^ (w * 2 ^ d) * blockPack w d f (2 * g + 1) := by
  unfold blockPack
  rw [pow_succ', two_mul, word_split, ← pow_mul]
  congr 1
  · apply word_congr; intro i _; congr 1; ring
  · congr 1
    apply word_congr; intro i _; congr 1; ring

theorem blockPack_lt (w d : ℕ) (f : ℕ → ℕ) (g : ℕ)
    (hf : ∀ i, i < (g + 1) * 2 ^ d → f i < 2 ^ w) :
    blockPack w d f g < 2 ^ (w * 2 ^ d) := by
  apply word_lt
  intro i hi
  exact hf (g * 2 ^ d + i) (by nlinarith)

theorem word_blockPack_regroup (S w d logG : ℕ) (f : ℕ → ℕ) :
    word (2 ^ (2 * S * 2 ^ d)) (2 ^ logG)
        (fun g => blockPack w d f (2 * g) + 2 ^ (S * 2 ^ d) * blockPack w d f (2 * g + 1)) =
      word (2 ^ (S * 2 ^ d)) (2 ^ (logG + 1)) (blockPack w d f) := by
  have h1 : 2 * S * 2 ^ d = (S * 2 ^ d) * 2 := by ring
  have hreg := regroup (S * 2 ^ d) 2 (2 ^ logG) (fun r g => blockPack w d f (2 * g + r))
  rw [← h1] at hreg
  have h2 : word (2 ^ (2 * S * 2 ^ d)) (2 ^ logG)
      (fun g => blockPack w d f (2 * g) + 2 ^ (S * 2 ^ d) * blockPack w d f (2 * g + 1)) =
      word (2 ^ (2 * S * 2 ^ d)) (2 ^ logG)
        (fun b => word (2 ^ (S * 2 ^ d)) 2 (fun r => blockPack w d f (2 * b + r))) := by
    apply word_congr
    intro g _
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, add_zero, mul_comm (blockPack w d f (2 * g + 1)) (2 ^ (S * 2 ^ d))]
  rw [h2, ← hreg, show 2 * 2 ^ logG = 2 ^ (logG + 1) by rw [pow_succ']]
  apply word_congr
  intro L _
  have : 2 * (L / 2) + L % 2 = L := by omega
  rw [this]

theorem blockPack_even_lt (w d logG : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + (d + 1)), f i < 2 ^ w) :
    ∀ g < 2 ^ logG, blockPack w d f (2 * g) < 2 ^ (w * 2 ^ d) := fun g hg =>
  blockPack_lt w d f (2 * g) (fun i hi => hf i (by
    calc
      i < (2 * g + 1) * 2 ^ d := hi
      _ ≤ (2 * 2 ^ logG) * 2 ^ d := by apply Nat.mul_le_mul_right; omega
      _ = 2 ^ logG * (2 * 2 ^ d) := by ring
      _ = 2 ^ logG * 2 ^ (d + 1) := by rw [pow_succ']
      _ = 2 ^ (logG + (d + 1)) := by rw [← pow_add]))

theorem blockPack_odd_lt (w d logG : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + (d + 1)), f i < 2 ^ w) :
    ∀ g < 2 ^ logG, blockPack w d f (2 * g + 1) < 2 ^ (w * 2 ^ d) := fun g hg =>
  blockPack_lt w d f (2 * g + 1) (fun i hi => hf i (by
    calc
      i < (2 * g + 1 + 1) * 2 ^ d := hi
      _ ≤ (2 * 2 ^ logG) * 2 ^ d := by apply Nat.mul_le_mul_right; omega
      _ = 2 ^ logG * (2 * 2 ^ d) := by ring
      _ = 2 ^ logG * 2 ^ (d + 1) := by rw [pow_succ']
      _ = 2 ^ (logG + (d + 1)) := by rw [← pow_add]))

theorem mkMask_eq_rep (S w d logG : ℕ) (hw : 0 < w) (hS : w ≤ S) :
    rep2T (Nat.shiftLeft S (Nat.add d 1)) logG
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul w (Nat.shiftLeft 1 d))) 1) =
      rep (2 * S * 2 ^ d) (2 ^ logG) (2 ^ (w * 2 ^ d) - 1) := by
  have hLs : Nat.shiftLeft S (Nat.add d 1) = 2 * S * 2 ^ d := by
    change S <<< (d + 1) = _
    rw [Nat.shiftLeft_eq, pow_succ']
    ring
  have h1d : Nat.shiftLeft 1 d = 2 ^ d := by
    change 1 <<< d = _
    rw [Nat.one_shiftLeft]
  have h1w : Nat.shiftLeft 1 (Nat.mul w (Nat.shiftLeft 1 d)) = 2 ^ (w * 2 ^ d) := by
    rw [h1d]
    change 1 <<< (w * 2 ^ d) = _
    rw [Nat.one_shiftLeft]
  have hst : 0 < 2 * S * 2 ^ d := Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) (Nat.two_pow_pos d)
  have hmask : 2 ^ (w * 2 ^ d) - 1 < 2 ^ (2 * S * 2 ^ d) := by
    have h1 : w * 2 ^ d ≤ 2 * S * 2 ^ d := by nlinarith
    have h2 : 2 ^ (w * 2 ^ d) ≤ 2 ^ (2 * S * 2 ^ d) := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 1 ≤ 2 ^ (w * 2 ^ d) := Nat.one_le_two_pow
    omega
  rw [hLs, h1w]
  exact rep2T_eq_rep logG (2 * S * 2 ^ d) (2 ^ (w * 2 ^ d) - 1) hst hmask

theorem expandM_step (S w d logG : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + (d + 1)), f i < 2 ^ w) :
    let h := 2 ^ d
    let m := rep (2 * S * h) (2 ^ logG) (2 ^ (w * h) - 1)
    let x := word (2 ^ (S * 2 ^ (d + 1))) (2 ^ logG) (blockPack w (d + 1) f)
    let lo := Nat.land x m
    Nat.lor lo (Nat.shiftLeft (Nat.sub x lo) ((S - w) * h)) =
      word (2 ^ (S * 2 ^ d)) (2 ^ (logG + 1)) (blockPack w d f) := by
  intro h m x lo
  have hh : 0 < h := Nat.two_pow_pos d
  have hL : 0 < 2 * S * h := Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh
  have hwh_le : w * h ≤ 2 * S * h := by nlinarith
  have hx_eq : x = word (2 ^ (2 * S * h)) (2 ^ logG)
      (fun g => blockPack w d f (2 * g) + 2 ^ (w * h) * blockPack w d f (2 * g + 1)) := by
    dsimp only [x]
    rw [show S * 2 ^ (d + 1) = 2 * S * h by dsimp [h]; rw [pow_succ']; ring]
    apply word_congr
    intro g _
    exact blockPack_succ w d f g
  have ha_lt := blockPack_even_lt w d logG f hf
  have hb_lt := blockPack_odd_lt w d logG f hf
  have hbw_lt : ∀ g < 2 ^ logG, 2 ^ (w * h) * blockPack w d f (2 * g + 1) < 2 ^ (2 * S * h) := by
    intro g hg
    have h2 : 2 ^ (w * h) * blockPack w d f (2 * g + 1) < 2 ^ (w * h) * 2 ^ (w * h) :=
      Nat.mul_lt_mul_of_pos_left (hb_lt g hg) (Nat.two_pow_pos _)
    rw [← pow_add] at h2
    exact h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hlo : lo = word (2 ^ (2 * S * h)) (2 ^ logG) (fun g => blockPack w d f (2 * g)) := by
    change x &&& m = _
    rw [hx_eq]
    exact word_and_rep_mask (2 * S * h) (w * h) (w * h) (2 ^ logG) (le_refl _) hwh_le hL _ _ ha_lt hbw_lt
  have hsub : Nat.sub x lo = word (2 ^ (2 * S * h)) (2 ^ logG)
      (fun g => 2 ^ (w * h) * blockPack w d f (2 * g + 1)) := by
    change x - lo = _
    apply Nat.sub_eq_of_eq_add
    rw [hx_eq, hlo, word_add]
    apply word_congr; intro g _; ring
  have hsh : Nat.shiftLeft (Nat.sub x lo) ((S - w) * h) =
      word (2 ^ (2 * S * h)) (2 ^ logG) (fun g => 2 ^ (S * h) * blockPack w d f (2 * g + 1)) := by
    change (Nat.sub x lo) <<< ((S - w) * h) = _
    rw [hsub, Nat.shiftLeft_eq, word_mul_right]
    apply word_congr
    intro g _
    rw [← mul_comm (2 ^ ((S - w) * h)), ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hS]
  have hbs_lt : ∀ g < 2 ^ logG, 2 ^ (S * h) * blockPack w d f (2 * g + 1) < 2 ^ (2 * S * h) := by
    intro g hg
    have h1 := (hb_lt g hg).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right (2 ^ d) hS))
    have h2 : 2 ^ (S * h) * blockPack w d f (2 * g + 1) < 2 ^ (S * h) * 2 ^ (S * h) :=
      Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
    rw [← pow_add, show S * h + S * h = 2 * S * h by ring] at h2
    exact h2
  have ha_lt_S : ∀ g < 2 ^ logG, blockPack w d f (2 * g) < 2 ^ (S * h) := fun g hg =>
    (ha_lt g hg).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right (2 ^ d) hS))
  change lo ||| Nat.shiftLeft (Nat.sub x lo) ((S - w) * h) = _
  rw [hsh, hlo, word_or_disjoint_hi (2 * S * h) (S * h) (2 ^ logG) (by nlinarith) hL _ _ ha_lt_S hbs_lt]
  exact word_blockPack_regroup S w d logG f

theorem expandM_aux (S w : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ) :
    ∀ (d logG : ℕ), (∀ i < 2 ^ (logG + d), f i < 2 ^ w) →
      expandM S w d (mkMasks S w d logG)
        (word (2 ^ (S * 2 ^ d)) (2 ^ logG) (blockPack w d f)) =
      word (2 ^ S) (2 ^ (logG + d)) f
  | 0, logG, _ => by
    simp only [mkMasks, expandM, pow_zero, mul_one, add_zero]
    apply word_congr
    intro g _
    simp [blockPack, word]
  | d + 1, logG, hf => by
    unfold mkMasks expandM
    dsimp only
    have hstep := expandM_step S w d logG hw hS f hf
    have hmul_sh : Nat.mul (Nat.sub S w) (Nat.shiftLeft 1 d) = (S - w) * 2 ^ d := by
      have h1d : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; rw [Nat.one_shiftLeft]
      rw [h1d]; rfl
    have hm_eq := mkMask_eq_rep S w d logG hw hS
    rw [hm_eq, hmul_sh]
    dsimp only at hstep
    rw [hstep]
    have ih := expandM_aux S w hw hS f d (logG + 1) (by
      intro i hi; exact hf i (by rwa [show logG + 1 + d = logG + (d + 1) by ring] at hi))
    rwa [show logG + 1 + d = logG + (d + 1) by ring] at ih

theorem expandM_word (S w d : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ d, f i < 2 ^ w) :
    expandM S w d (mkMasks S w d 0) (word (2 ^ w) (2 ^ d) f) = word (2 ^ S) (2 ^ d) f := by
  have h := expandM_aux S w hw hS f d 0 (by simpa using hf)
  simp only [pow_zero, zero_add] at h
  have hstart : word (2 ^ (S * 2 ^ d)) 1 (blockPack w d f) = word (2 ^ w) (2 ^ d) f := by
    simp [word, blockPack]
  rwa [hstart] at h

theorem compactM_step (S w d logG : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + (d + 1)), f i < 2 ^ w) :
    let h := 2 ^ d
    let m := rep (2 * S * h) (2 ^ logG) (2 ^ (w * h) - 1)
    let y := word (2 ^ (S * h)) (2 ^ (logG + 1)) (blockPack w d f)
    let lo := Nat.land y m
    Nat.lor lo (Nat.shiftRight (Nat.sub y lo) ((S - w) * h)) =
      word (2 ^ (S * 2 ^ (d + 1))) (2 ^ logG) (blockPack w (d + 1) f) := by
  intro h m y lo
  have hh : 0 < h := Nat.two_pow_pos d
  have hL : 0 < 2 * S * h := Nat.mul_pos (Nat.mul_pos two_pos (hw.trans_le hS)) hh
  have hwh_le_Sh : w * h ≤ S * h := Nat.mul_le_mul_right h hS
  have hSh_le : S * h ≤ 2 * S * h := by nlinarith
  have hwh_le : w * h ≤ 2 * S * h := by nlinarith
  have hy_eq : y = word (2 ^ (2 * S * h)) (2 ^ logG)
      (fun g => blockPack w d f (2 * g) + 2 ^ (S * h) * blockPack w d f (2 * g + 1)) :=
    (word_blockPack_regroup S w d logG f).symm
  have ha_lt := blockPack_even_lt w d logG f hf
  have hb_lt := blockPack_odd_lt w d logG f hf
  have hbs_lt : ∀ g < 2 ^ logG, 2 ^ (S * h) * blockPack w d f (2 * g + 1) < 2 ^ (2 * S * h) := by
    intro g hg
    have h1 := (hb_lt g hg).trans_le (Nat.pow_le_pow_right (by norm_num) hwh_le_Sh)
    have h2 : 2 ^ (S * h) * blockPack w d f (2 * g + 1) < 2 ^ (S * h) * 2 ^ (S * h) :=
      Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
    rw [← pow_add, show S * h + S * h = 2 * S * h by ring] at h2
    exact h2
  have hlo : lo = word (2 ^ (2 * S * h)) (2 ^ logG) (fun g => blockPack w d f (2 * g)) := by
    change y &&& m = _
    rw [hy_eq]
    exact word_and_rep_mask (2 * S * h) (w * h) (S * h) (2 ^ logG) hwh_le_Sh hSh_le hL _ _ ha_lt hbs_lt
  have hsub : Nat.sub y lo = word (2 ^ (2 * S * h)) (2 ^ logG)
      (fun g => 2 ^ (S * h) * blockPack w d f (2 * g + 1)) := by
    change y - lo = _
    apply Nat.sub_eq_of_eq_add
    rw [hy_eq, hlo, word_add]
    apply word_congr; intro g _; ring
  have hsh : Nat.shiftRight (Nat.sub y lo) ((S - w) * h) =
      word (2 ^ (2 * S * h)) (2 ^ logG) (fun g => 2 ^ (w * h) * blockPack w d f (2 * g + 1)) := by
    have hpow : 2 ^ (S * h) = 2 ^ ((S - w) * h) * 2 ^ (w * h) := by
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel hS]
    have hsub_mul : Nat.sub y lo =
        2 ^ ((S - w) * h) * word (2 ^ (2 * S * h)) (2 ^ logG)
          (fun g => 2 ^ (w * h) * blockPack w d f (2 * g + 1)) := by
      rw [hsub, word_mul_left]
      apply word_congr
      intro g _
      rw [← mul_assoc, ← hpow]
    change (Nat.sub y lo) >>> ((S - w) * h) = _
    rw [Nat.shiftRight_eq_div_pow, hsub_mul, Nat.mul_div_right _ (Nat.two_pow_pos _)]
  have hbw_lt : ∀ g < 2 ^ logG, 2 ^ (w * h) * blockPack w d f (2 * g + 1) < 2 ^ (2 * S * h) := by
    intro g hg
    have h2 : 2 ^ (w * h) * blockPack w d f (2 * g + 1) < 2 ^ (w * h) * 2 ^ (w * h) :=
      Nat.mul_lt_mul_of_pos_left (hb_lt g hg) (Nat.two_pow_pos _)
    rw [← pow_add] at h2
    exact h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  change lo ||| Nat.shiftRight (Nat.sub y lo) ((S - w) * h) = _
  rw [hsh, hlo, word_or_disjoint_hi (2 * S * h) (w * h) (2 ^ logG) hwh_le hL _ _ ha_lt hbw_lt]
  rw [show S * 2 ^ (d + 1) = 2 * S * h by dsimp [h]; rw [pow_succ']; ring]
  apply word_congr
  intro g _
  exact (blockPack_succ w d f g).symm

theorem compactM_aux (S w : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ) :
    ∀ (d logG : ℕ), (∀ i < 2 ^ (logG + d), f i < 2 ^ w) →
      compactM S w d (mkMasks S w d logG) (word (2 ^ S) (2 ^ (logG + d)) f) =
        word (2 ^ (S * 2 ^ d)) (2 ^ logG) (blockPack w d f)
  | 0, logG, _ => by
    simp only [mkMasks, compactM, pow_zero, mul_one, add_zero]
    apply word_congr
    intro g _
    simp [blockPack, word]
  | d + 1, logG, hf => by
    unfold mkMasks compactM
    dsimp only
    have ih := compactM_aux S w hw hS f d (logG + 1) (by
      intro i hi; exact hf i (by rwa [show logG + 1 + d = logG + (d + 1) by ring] at hi))
    rw [show logG + 1 + d = logG + (d + 1) by ring] at ih
    have hmul_sh : Nat.mul (Nat.sub S w) (Nat.shiftLeft 1 d) = (S - w) * 2 ^ d := by
      have h1d : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; rw [Nat.one_shiftLeft]
      rw [h1d]; rfl
    have hm_eq := mkMask_eq_rep S w d logG hw hS
    rw [ih, hm_eq, hmul_sh]
    exact compactM_step S w d logG hw hS f hf

theorem compactM_word (S w d : ℕ) (hw : 0 < w) (hS : w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ d, f i < 2 ^ w) :
    compactM S w d (mkMasks S w d 0) (word (2 ^ S) (2 ^ d) f) = word (2 ^ w) (2 ^ d) f := by
  have h := compactM_aux S w hw hS f d 0 (by simpa using hf)
  simp only [pow_zero, zero_add] at h
  have hend : word (2 ^ (S * 2 ^ d)) 1 (blockPack w d f) = word (2 ^ w) (2 ^ d) f := by
    simp [word, blockPack]
  rwa [hend] at h

theorem compactM_word_pad (S w d N : ℕ) (hw : 0 < w) (hS : w ≤ S) (hN : N ≤ 2 ^ d) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ w) :
    compactM S w d (mkMasks S w d 0) (word (2 ^ S) N f) = word (2 ^ w) N f := by
  let fp (i : ℕ) : ℕ := if i < N then f i else 0
  have hfp : ∀ i < 2 ^ d, fp i < 2 ^ w := by
    intro i _
    dsimp [fp]
    split_ifs with h
    · exact hf i h
    · exact Nat.two_pow_pos w
  rw [word_pad (2 ^ S) N (2 ^ d) f hN, word_pad (2 ^ w) N (2 ^ d) f hN]
  exact compactM_word S w d hw hS fp hfp

def masks12to36 (d : ℕ) : List ℕ := mkMasks 36 12 d 0

def dsum0 (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => Nat.mod x B + dsum0 B n (Nat.div x B)

def dsumChunk4 (w m4 d4 X : ℕ) : ℕ :=
  let w2 := Nat.add w w
  let w3 := Nat.add w2 w
  Nat.add (Nat.add (Nat.add
    (Nat.mod (Nat.land X m4) d4)
    (Nat.mod (Nat.land (Nat.shiftRight X w) m4) d4))
    (Nat.mod (Nat.land (Nat.shiftRight X w2) m4) d4))
    (Nat.mod (Nat.land (Nat.shiftRight X w3) m4) d4)

def mulCert4 (w bits maskM m4 d4 X dX Y dY : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let p := Nat.mul X Y
  let lo := Nat.land p maskM
  let hi := Nat.shiftRight p bits
  let dlo := dsumChunk4 w m4 d4 lo
  let dhi := dsumChunk4 w m4 d4 hi
  (Nat.beq (Nat.add dlo dhi) (Nat.mul dX dY), lo, dlo, hi, dhi)

def sqrCert4 (w bits maskM m4 d4 X dX : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let p := Nat.pow X 2
  let lo := Nat.land p maskM
  let hi := Nat.shiftRight p bits
  let dlo := dsumChunk4 w m4 d4 lo
  let dhi := dsumChunk4 w m4 d4 hi
  (Nat.beq (Nat.add dlo dhi) (Nat.pow dX 2), lo, dlo, hi, dhi)

theorem nat_pow_two (x : ℕ) : Nat.pow x 2 = Nat.mul x x := by
  change x ^ 2 = x * x
  ring

theorem sqrCert4_eq_mulCert4 (w bits maskM m4 d4 X dX : ℕ) :
    sqrCert4 w bits maskM m4 d4 X dX = mulCert4 w bits maskM m4 d4 X dX X dX := by
  simp only [sqrCert4, mulCert4, nat_pow_two]

theorem dsum0_succ (B n x : ℕ) : dsum0 B (n + 1) x = x % B + dsum0 B n (x / B) := rfl

theorem dsum0_eq_sum (B : ℕ) :
    ∀ (n x : ℕ), dsum0 B n x = ∑ k ∈ range n, (x / B ^ k) % B := by
  intro n
  induction n with
  | zero => intro x; simp [dsum0]
  | succ n ih =>
    intro x
    rw [dsum0_succ, ih (x / B), Finset.sum_range_succ', pow_zero, Nat.div_one, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ', Nat.div_div_eq_div_mul]

theorem dsum0_split (B m n x : ℕ) (_hB : 0 < B) :
    dsum0 B (m + n) x = dsum0 B m (x % B ^ m) + dsum0 B n (x / B ^ m) := by
  rw [dsum0_eq_sum, dsum0_eq_sum, dsum0_eq_sum, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hpow : B ^ m = B ^ k * B ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hk'.le]
    have hdvd : B ∣ B ^ (m - k) := dvd_pow_self B (by omega)
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd]
  · apply Finset.sum_congr rfl
    intro k _
    rw [pow_add, Nat.div_div_eq_div_mul]

theorem dsum0_poly (B : ℕ) (hB : 2 ≤ B) :
    ∀ (n carry : ℕ) (c : ℕ → ℕ),
      let X := carry + ∑ k ∈ range n, c k * B ^ k
      dsum0 B n X ≤ carry + ∑ k ∈ range n, c k ∧
      (dsum0 B n X = carry + ∑ k ∈ range n, c k →
        X < B ^ n ∧
        (n = 0 → carry = 0) ∧
        ∀ k < n, (X / B ^ k) % B = (if k = 0 then carry + c 0 else c k) ∧
          (if k = 0 then carry + c 0 else c k) < B) := by
  intro n
  induction n with
  | zero =>
    intro carry c
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, dsum0, pow_zero]
    refine ⟨Nat.zero_le _, fun h => ?_⟩
    have hc0 : carry = 0 := h.symm
    exact ⟨by omega, fun _ => hc0, fun k hk => by omega⟩
  | succ n ih =>
    intro carry c
    have hBpos : 0 < B := by omega
    let Y := ∑ k ∈ range n, c (k + 1) * B ^ k
    have hsumX : carry + ∑ k ∈ range (n + 1), c k * B ^ k = (carry + c 0) + B * Y := by
      rw [Finset.sum_range_succ', pow_zero, mul_one]
      have hY : ∑ k ∈ range n, c (k + 1) * B ^ (k + 1) = B * Y := by
        dsimp only [Y]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ']
        ring
      rw [hY]
      ring
    have hsumC : carry + ∑ k ∈ range (n + 1), c k = (carry + c 0) + ∑ k ∈ range n, c (k + 1) := by
      rw [Finset.sum_range_succ']
      ring
    set r := (carry + c 0) % B
    set q := (carry + c 0) / B
    have hdm : r + B * q = carry + c 0 := by
      dsimp only [r, q]
      rw [add_comm]
      exact Nat.div_add_mod (carry + c 0) B
    have hXmod : ((carry + c 0) + B * Y) % B = r := by
      rw [Nat.add_mul_mod_self_left]
    have hXdiv : ((carry + c 0) + B * Y) / B = q + Y := by
      rw [Nat.add_mul_div_left _ _ hBpos]
    have hih := ih q (fun k => c (k + 1))
    change dsum0 B n (q + Y) ≤ q + ∑ k ∈ range n, c (k + 1) ∧
      (dsum0 B n (q + Y) = q + ∑ k ∈ range n, c (k + 1) →
        q + Y < B ^ n ∧ (n = 0 → q = 0) ∧
        ∀ k < n, ((q + Y) / B ^ k) % B = (if k = 0 then q + c 1 else c (k + 1)) ∧
          (if k = 0 then q + c 1 else c (k + 1)) < B) at hih
    dsimp only
    rw [hsumX, hsumC, dsum0_succ, hXmod, hXdiv]
    have hrq : r + q ≤ carry + c 0 := by
      have : q ≤ B * q := Nat.le_mul_of_pos_left q hBpos
      omega
    refine ⟨by have := hih.1; omega, fun heq => ?_⟩
    have hq0 : q = 0 := by
      have h1 := hih.1
      have h2 : (B - 1) * q + (r + q) = carry + c 0 := by
        have hBq : (B - 1) * q + q = B * q := by
          cases B with
          | zero => omega
          | succ b => simp [Nat.succ_mul]
        omega
      have h3 : (B - 1) * q = 0 := by omega
      rcases Nat.mul_eq_zero.mp h3 with hb | hq
      · omega
      · exact hq
    have hlt0 : carry + c 0 < B := by
      have : r < B := Nat.mod_lt _ hBpos
      rw [hq0, mul_zero, add_zero] at hdm
      omega
    have hr_eq : r = carry + c 0 := by
      rw [hq0, mul_zero, add_zero] at hdm
      exact hdm
    have hih_eq : dsum0 B n (q + Y) = q + ∑ k ∈ range n, c (k + 1) := by
      rw [hq0, zero_add]
      rw [hr_eq, hq0, zero_add] at heq
      omega
    obtain ⟨hYlt, _, hYdig⟩ := hih.2 hih_eq
    rw [hq0, zero_add] at hYlt hYdig
    have hXlt : (carry + c 0) + B * Y < B ^ (n + 1) := by
      rw [pow_succ']
      have : Y + 1 ≤ B ^ n := hYlt
      calc
        (carry + c 0) + B * Y < B + B * Y := by omega
        _ = B * (Y + 1) := by ring
        _ ≤ B * B ^ n := Nat.mul_le_mul_left B this
    refine ⟨hXlt, fun h => by omega, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one, ↓reduceIte]
      rw [hXmod, hr_eq]
      exact ⟨rfl, hlt0⟩
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hXdiv, hq0, zero_add]
      have hd := hYdig k' (by omega)
      cases k' with
      | zero => simpa using hd
      | succ k'' => simpa using hd

theorem dsum0_word (B n : ℕ) (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ k < n, f k < B) :
    dsum0 B n (word B n f) = ∑ k ∈ range n, f k := by
  induction n generalizing f with
  | zero => simp [dsum0]
  | succ n ih =>
    have hsplit : word B (n + 1) f = f 0 + B * word B n (fun k => f (k + 1)) := by
      unfold word
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ']
      ring
    rw [hsplit, dsum0_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ _)),
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ _)), zero_add,
      ih (fun k => f (k + 1)) (fun k hk => hf (k + 1) (by omega)), Finset.sum_range_succ', add_comm]

theorem dsumChunk4_eq (w L4 X : ℕ) (hw : 0 < w)
    (hL : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1) (_hX : X < 2 ^ (4 * w * L4)) :
    dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) X =
      dsum0 (2 ^ w) (4 * L4) X := by
  have hw4 : 0 < 4 * w := by omega
  have hwle : w ≤ 4 * w := by omega
  let g (r j : ℕ) : ℕ := (X / 2 ^ (w * (4 * j + r))) % 2 ^ w
  have hg_lt (r j : ℕ) : g r j < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hg_lt4 (r j : ℕ) : g r j < 2 ^ (4 * w) :=
    (hg_lt r j).trans_le (Nat.pow_le_pow_right (by norm_num) hwle)
  have hmask_lt : (1 <<< w) - 1 < 2 ^ (4 * w) := by
    rw [Nat.one_shiftLeft]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by norm_num) hwle
    omega
  have hxr (r : ℕ) (hr : r < 4) :
      (X >>> (w * r)) &&& rep (4 * w) L4 ((1 <<< w) - 1) = word (2 ^ (4 * w)) L4 (g r) := by
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < 4 * w * L4
    · let j := p / (4 * w)
      let b := p % (4 * w)
      have hj : j < L4 := Nat.div_lt_of_lt_mul (by omega)
      have hb : b < 4 * w := Nat.mod_lt p hw4
      have hp_eq : p = 4 * w * j + b := (Nat.div_add_mod p (4 * w)).symm
      rw [hp_eq, Nat.testBit_and, Nat.testBit_shiftRight,
        rep_bit (4 * w) L4 _ j b hw4 hmask_lt hj hb,
        bit_word (fun k _ => hg_lt4 r k) hj hb,
        Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hbw : b < w
      · simp only [hbw, decide_true, Bool.and_true]
        dsimp only [g]
        rw [Nat.testBit_mod_two_pow, decide_eq_true hbw, Bool.true_and,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        congr 1
        ring
      · simp only [hbw, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hg_lt r j).trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
    · have hbig : 2 ^ (4 * w * L4) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hrep_lt : rep (4 * w) L4 ((1 <<< w) - 1) < 2 ^ (4 * w * L4) := by
        rw [rep_eq (4 * w) L4 _ hw4]
        exact word_lt (4 * w) L4 _ (fun _ _ => hmask_lt)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (hrep_lt.trans_le hbig), Bool.and_false,
        Nat.testBit_lt_two_pow ((word_lt (4 * w) L4 _ (fun k _ => hg_lt4 r k)).trans_le hbig)]
  have hmod (r : ℕ) (hr : r < 4) :
      ((X >>> (w * r)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) =
        ∑ j ∈ range L4, g r j := by
    rw [hxr r hr]
    have htot : total (g r) L4 < 2 ^ (4 * w) - 1 := by
      unfold total
      calc
        ∑ j ∈ range L4, g r j ≤ ∑ _j ∈ range L4, 2 ^ w := Finset.sum_le_sum (fun j _ => (hg_lt r j).le)
        _ = L4 * 2 ^ w := by simp
        _ ≤ L4 * L4 * 2 ^ w := by
          by_cases h0 : L4 = 0
          · simp [h0]
          · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right L4 (Nat.pos_of_ne_zero h0))
        _ < 2 ^ (4 * w) - 1 := hL
    have hmom : moment (g r) L4 < 2 ^ (4 * w) - 1 := by
      unfold moment
      calc
        ∑ j ∈ range L4, j * g r j ≤ ∑ _j ∈ range L4, L4 * 2 ^ w := Finset.sum_le_sum (fun j hj =>
          Nat.mul_le_mul (mem_range.mp hj).le (hg_lt r j).le)
        _ = L4 * L4 * 2 ^ w := by simp [mul_assoc]
        _ < 2 ^ (4 * w) - 1 := hL
    exact (recover_shift (4 * w) L4 (g r) htot hmom).1
  unfold dsumChunk4
  change ((X &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1)) +
    (((X >>> w) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1)) +
    (((X >>> (w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1)) +
    (((X >>> (w + w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1)) = _
  rw [show X &&& rep (4 * w) L4 ((1 <<< w) - 1) =
        (X >>> (w * 0)) &&& rep (4 * w) L4 ((1 <<< w) - 1) by simp,
    show (X >>> w) = X >>> (w * 1) by simp,
    show (X >>> (w + w)) = X >>> (w * 2) by rw [show w + w = w * 2 by ring],
    show (X >>> (w + w + w)) = X >>> (w * 3) by rw [show w + w + w = w * 3 by ring],
    hmod 0 (by norm_num), hmod 1 (by norm_num), hmod 2 (by norm_num), hmod 3 (by norm_num),
    dsum0_eq_sum]
  have hpart : ∀ n : ℕ, ∑ k ∈ range (4 * n), (X / (2 ^ w) ^ k) % 2 ^ w =
      (∑ j ∈ range n, g 0 j) + (∑ j ∈ range n, g 1 j) +
      (∑ j ∈ range n, g 2 j) + (∑ j ∈ range n, g 3 j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 4 * (n + 1) = 4 * n + 4 by ring, Finset.sum_range_add, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, g, ← pow_mul]
      ring
  exact (hpart L4).symm

theorem mulCert4_sound (w L4 : ℕ) (hw : 0 < w)
    (hL4 : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ k < 4 * L4, fa k < 2 ^ w)
    (hfb : ∀ k < 4 * L4, fb k < 2 ^ w)
    (A B dA dB : ℕ)
    (hA : A = word (2 ^ w) (4 * L4) fa)
    (hB : B = word (2 ^ w) (4 * L4) fb)
    (hdA : dA = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A)
    (hdB : dB = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) B)
    (hok : (mulCert4 w (4 * w * L4) ((1 <<< (4 * w * L4)) - 1)
        (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A dA B dB).1 = true) :
    let res := mulCert4 w (4 * w * L4) ((1 <<< (4 * w * L4)) - 1)
        (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A dA B dB
    (∀ j < 8 * L4, conv fa fb (4 * L4) (4 * L4) j < 2 ^ w) ∧
    (∀ j < 8 * L4, lane w j (A * B) = conv fa fb (4 * L4) (4 * L4) j) ∧
    res.2.1 = word (2 ^ w) (4 * L4) (conv fa fb (4 * L4) (4 * L4)) ∧
    res.2.2.1 = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) res.2.1 ∧
    res.2.2.2.1 = word (2 ^ w) (4 * L4) (fun j => conv fa fb (4 * L4) (4 * L4) (4 * L4 + j)) ∧
    res.2.2.2.2 = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) res.2.2.2.1 ∧
    (∀ j < 4 * L4, lane w j res.2.1 = conv fa fb (4 * L4) (4 * L4) j) ∧
    (∀ j < 4 * L4, lane w j res.2.2.2.1 = conv fa fb (4 * L4) (4 * L4) (4 * L4 + j)) := by
  have hw2 : 2 ≤ 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    simpa using this
  have h4w : w * (4 * L4) = 4 * w * L4 := by ring
  have h8 : 4 * L4 + 4 * L4 = 8 * L4 := by ring
  have hAlt : A < 2 ^ (4 * w * L4) := by
    rw [hA, ← h4w]
    exact word_lt w (4 * L4) fa hfa
  have hBlt : B < 2 ^ (4 * w * L4) := by
    rw [hB, ← h4w]
    exact word_lt w (4 * L4) fb hfb
  have hlo_lt : (A * B) &&& ((1 <<< (4 * w * L4)) - 1) < 2 ^ (4 * w * L4) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhi_lt : (A * B) >>> (4 * w * L4) < 2 ^ (4 * w * L4) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hAlt hBlt)
  have hdA_eq : dA = dsum0 (2 ^ w) (4 * L4) A := by
    rw [hdA, dsumChunk4_eq w L4 A hw hL4 hAlt]
  have hdB_eq : dB = dsum0 (2 ^ w) (4 * L4) B := by
    rw [hdB, dsumChunk4_eq w L4 B hw hL4 hBlt]
  unfold mulCert4 at hok ⊢
  change (dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1)
      ((A * B) &&& ((1 <<< (4 * w * L4)) - 1)) +
    dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1)
      ((A * B) >>> (4 * w * L4)) == dA * dB) = true at hok
  simp only [beq_iff_eq] at hok
  rw [dsumChunk4_eq w L4 _ hw hL4 hlo_lt, dsumChunk4_eq w L4 _ hw hL4 hhi_lt, hdA_eq, hdB_eq] at hok
  have hds_AB : dsum0 (2 ^ w) (8 * L4) (A * B) =
      dsum0 (2 ^ w) (4 * L4) A * dsum0 (2 ^ w) (4 * L4) B := by
    rw [show 8 * L4 = 4 * L4 + 4 * L4 by ring, dsum0_split _ _ _ _ (Nat.two_pow_pos w)]
    have hpow : (2 ^ w : ℕ) ^ (4 * L4) = 2 ^ (4 * w * L4) := by rw [← pow_mul, h4w]
    rw [hpow, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow,
      show 2 ^ (4 * w * L4) = 1 <<< (4 * w * L4) from (Nat.one_shiftLeft _).symm]
    exact hok
  have hAB_word : A * B = word (2 ^ w) (8 * L4) (conv fa fb (4 * L4) (4 * L4)) := by
    rw [hA, hB, word_mul (2 ^ w) (4 * L4) (4 * L4) fa fb, h8]
  have hAB_poly : A * B = ∑ k ∈ range (8 * L4), conv fa fb (4 * L4) (4 * L4) k * (2 ^ w) ^ k :=
    hAB_word
  have hsum_conv : ∑ k ∈ range (8 * L4), conv fa fb (4 * L4) (4 * L4) k =
      dsum0 (2 ^ w) (4 * L4) A * dsum0 (2 ^ w) (4 * L4) B := by
    rw [hA, hB, dsum0_word (2 ^ w) _ (Nat.two_pow_pos w) fa hfa,
      dsum0_word (2 ^ w) _ (Nat.two_pow_pos w) fb hfb]
    have h1 := word_mul 1 (4 * L4) (4 * L4) fa fb
    simp only [word, one_pow, mul_one, h8] at h1
    exact h1.symm
  have hpoly := (dsum0_poly (2 ^ w) hw2 (8 * L4) 0 (conv fa fb (4 * L4) (4 * L4))).2
    (by rw [zero_add, ← hAB_poly, zero_add, hsum_conv]; exact hds_AB)
  have hc_lt (k : ℕ) (hk : k < 8 * L4) : conv fa fb (4 * L4) (4 * L4) k < 2 ^ w := by
    have hd := (hpoly.2.2 k hk).2
    split_ifs at hd with hk0
    · subst hk0; simpa using hd
    · simpa using hd
  have hlo_eq : (A * B) &&& ((1 <<< (4 * w * L4)) - 1) =
      word (2 ^ w) (4 * L4) (conv fa fb (4 * L4) (4 * L4)) := by
    rw [hAB_word, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← h4w,
      word_mod w (8 * L4) (4 * L4) _ hc_lt (by omega)]
  have hhi_eq : (A * B) >>> (4 * w * L4) =
      word (2 ^ w) (4 * L4) (fun j => conv fa fb (4 * L4) (4 * L4) (4 * L4 + j)) := by
    rw [hAB_word, ← h4w, word_shr w (8 * L4) (4 * L4) _ hc_lt (by omega),
      show 8 * L4 - 4 * L4 = 4 * L4 by omega]
  refine ⟨hc_lt, fun j hj => ?_, ?_, rfl, ?_, rfl, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hAB_word]
    exact lane_word w (8 * L4) _ hc_lt hj
  · exact hlo_eq
  · exact hhi_eq
  · change lane w j ((A * B) &&& ((1 <<< (4 * w * L4)) - 1)) = _
    rw [hlo_eq]
    exact lane_word w (4 * L4) _ (fun k hk => hc_lt k (by omega)) hj
  · change lane w j ((A * B) >>> (4 * w * L4)) = _
    rw [hhi_eq]
    exact lane_word w (4 * L4) _ (fun k hk => hc_lt (4 * L4 + k) (by omega)) hj

theorem sqrCert4_sound (w L4 : ℕ) (hw : 0 < w)
    (hL4 : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1)
    (fa : ℕ → ℕ)
    (hfa : ∀ k < 4 * L4, fa k < 2 ^ w)
    (A dA : ℕ)
    (hA : A = word (2 ^ w) (4 * L4) fa)
    (hdA : dA = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A)
    (hok : (sqrCert4 w (4 * w * L4) ((1 <<< (4 * w * L4)) - 1)
        (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A dA).1 = true) :
    let res := sqrCert4 w (4 * w * L4) ((1 <<< (4 * w * L4)) - 1)
        (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A dA
    (∀ j < 8 * L4, conv fa fa (4 * L4) (4 * L4) j < 2 ^ w) ∧
    (∀ j < 8 * L4, lane w j (Nat.pow A 2) = conv fa fa (4 * L4) (4 * L4) j) ∧
    res.2.1 = word (2 ^ w) (4 * L4) (conv fa fa (4 * L4) (4 * L4)) ∧
    res.2.2.1 = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) res.2.1 ∧
    res.2.2.2.1 = word (2 ^ w) (4 * L4) (fun j => conv fa fa (4 * L4) (4 * L4) (4 * L4 + j)) ∧
    res.2.2.2.2 = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) res.2.2.2.1 ∧
    (∀ j < 4 * L4, lane w j res.2.1 = conv fa fa (4 * L4) (4 * L4) j) ∧
    (∀ j < 4 * L4, lane w j res.2.2.2.1 = conv fa fa (4 * L4) (4 * L4) (4 * L4 + j)) := by
  have hok' : (mulCert4 w (4 * w * L4) ((1 <<< (4 * w * L4)) - 1)
      (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A dA A dA).1 = true := by
    rwa [← sqrCert4_eq_mulCert4]
  have hm := mulCert4_sound w L4 hw hL4 fa fa hfa hfa A A dA dA hA hA hdA hdA hok'
  dsimp only
  rw [sqrCert4_eq_mulCert4, nat_pow_two]
  exact hm

def dsumChunk144 (m144 d144 X : ℕ) : ℕ :=
  dsumChunk4 36 m144 d144 X

def mulCert36 (bits maskM m144 d144 X dX Y dY : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  mulCert4 36 bits maskM m144 d144 X dX Y dY

def sqrCert36 (bits maskM m144 d144 X dX : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  sqrCert4 36 bits maskM m144 d144 X dX

theorem mulCert36_sound (L144 : ℕ) (hL144 : L144 * L144 * 2 ^ 36 < 2 ^ 144 - 1)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ k < 4 * L144, fa k < 2 ^ 36)
    (hfb : ∀ k < 4 * L144, fb k < 2 ^ 36)
    (A B dA dB : ℕ)
    (hA : A = word (2 ^ 36) (4 * L144) fa)
    (hB : B = word (2 ^ 36) (4 * L144) fb)
    (hdA : dA = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) A)
    (hdB : dB = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) B)
    (hok : (mulCert36 (144 * L144) ((1 <<< (144 * L144)) - 1)
        (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) A dA B dB).1 = true) :
    let res := mulCert36 (144 * L144) ((1 <<< (144 * L144)) - 1)
        (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) A dA B dB
    (∀ j < 8 * L144, conv fa fb (4 * L144) (4 * L144) j < 2 ^ 36) ∧
    (∀ j < 8 * L144, lane 36 j (A * B) = conv fa fb (4 * L144) (4 * L144) j) ∧
    res.2.1 = word (2 ^ 36) (4 * L144) (conv fa fb (4 * L144) (4 * L144)) ∧
    res.2.2.1 = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) res.2.1 ∧
    res.2.2.2.1 = word (2 ^ 36) (4 * L144) (fun j => conv fa fb (4 * L144) (4 * L144) (4 * L144 + j)) ∧
    res.2.2.2.2 = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) res.2.2.2.1 ∧
    (∀ j < 4 * L144, lane 36 j res.2.1 = conv fa fb (4 * L144) (4 * L144) j) ∧
    (∀ j < 4 * L144, lane 36 j res.2.2.2.1 = conv fa fb (4 * L144) (4 * L144) (4 * L144 + j)) :=
  mulCert4_sound 36 L144 (by norm_num) hL144 fa fb hfa hfb A B dA dB hA hB hdA hdB hok

theorem sqrCert36_sound (L144 : ℕ) (hL144 : L144 * L144 * 2 ^ 36 < 2 ^ 144 - 1)
    (fa : ℕ → ℕ)
    (hfa : ∀ k < 4 * L144, fa k < 2 ^ 36)
    (A dA : ℕ)
    (hA : A = word (2 ^ 36) (4 * L144) fa)
    (hdA : dA = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) A)
    (hok : (sqrCert36 (144 * L144) ((1 <<< (144 * L144)) - 1)
        (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) A dA).1 = true) :
    let res := sqrCert36 (144 * L144) ((1 <<< (144 * L144)) - 1)
        (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) A dA
    (∀ j < 8 * L144, conv fa fa (4 * L144) (4 * L144) j < 2 ^ 36) ∧
    (∀ j < 8 * L144, lane 36 j (Nat.pow A 2) = conv fa fa (4 * L144) (4 * L144) j) ∧
    res.2.1 = word (2 ^ 36) (4 * L144) (conv fa fa (4 * L144) (4 * L144)) ∧
    res.2.2.1 = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) res.2.1 ∧
    res.2.2.2.1 = word (2 ^ 36) (4 * L144) (fun j => conv fa fa (4 * L144) (4 * L144) (4 * L144 + j)) ∧
    res.2.2.2.2 = dsumChunk144 (rep 144 L144 ((1 <<< 36) - 1)) ((1 <<< 144) - 1) res.2.2.2.1 ∧
    (∀ j < 4 * L144, lane 36 j res.2.1 = conv fa fa (4 * L144) (4 * L144) j) ∧
    (∀ j < 4 * L144, lane 36 j res.2.2.2.1 = conv fa fa (4 * L144) (4 * L144) (4 * L144 + j)) :=
  sqrCert4_sound 36 L144 (by norm_num) hL144 fa hfa A dA hA hdA hok

end T784G4.Stage2.MulCert
