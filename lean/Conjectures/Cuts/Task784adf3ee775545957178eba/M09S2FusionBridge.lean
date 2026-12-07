import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M04S1Anchors
import Conjectures.Cuts.Task784adf3ee775545957178eba.M07S2HatCoarsenP01

namespace T784G4.Stage2.FusionBridge

open Finset

def word (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * b ^ i

def lane (w i x : ℕ) : ℕ :=
  (x >>> (w * i)) % (2 ^ w)

def rep (L G v : ℕ) : ℕ :=
  ((1 <<< (L * G)) - 1) / ((1 <<< L) - 1) * v

def rep2T : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | step, k + 1, acc => rep2T (Nat.shiftLeft step 1) k (Nat.lor acc (Nat.shiftLeft acc step))

def mkMasks (S w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, logG =>
    let k := Nat.mul w (Nat.shiftLeft 1 d)
    let L := Nat.shiftLeft S (Nat.add d 1)
    rep2T L logG (Nat.sub (Nat.shiftLeft 1 k) 1) :: mkMasks S w d (Nat.add logG 1)

def compactM (S w : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | 0, _, x => x
  | d + 1, m :: ms, x =>
    let y := compactM S w d ms x
    let h := Nat.shiftLeft 1 d
    let lo := Nat.land y m
    Nat.lor lo (Nat.shiftRight (Nat.sub y lo) (Nat.mul (Nat.sub S w) h))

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

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (hle : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  apply word_congr
  intro i hi
  exact (Nat.sub_add_cancel (hle i hi)).symm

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

def sum6Window (p f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ d ∈ range 6, (if d ≤ i then f (i - d) else p (5 + i - d))

def slidingSum6Word96 (prev5 : ℕ) (w : ℕ) : ℕ :=
  let mask480 := Nat.sub (Nat.shiftLeft 1 480) 1
  let full := Nat.add (Nat.land prev5 mask480) (Nat.shiftLeft w 480)
  let s2 := Nat.add full (Nat.shiftRight full 96)
  let s4 := Nat.add s2 (Nat.shiftRight s2 192)
  Nat.add s4 (Nat.shiftRight s2 384)

def shiftFloor96 (sh : ℕ) (maskHi : ℕ) (w : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w sh) maskHi

def shiftCeil96 (sh : ℕ) (addMask maskHi : ℕ) (w : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add w addMask) sh) maskHi

theorem shiftFloor96_word (sh n m : ℕ) (hsh : sh ≤ 96) (hnm : n ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 96)
    (maskHi w : ℕ)
    (hmask : maskHi = rep 96 n ((1 <<< (96 - sh)) - 1))
    (hw : w = word (2 ^ 96) m f) :
    shiftFloor96 sh maskHi w = word (2 ^ 96) n (fun i => f i >>> sh) := by
  have h96 : (0 : ℕ) < 96 := by omega
  have hf_sh_lt : ∀ i < n, f i >>> sh < 2 ^ (96 - sh) := by
    intro i hi
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 96 = 2 ^ (96 - sh) * 2 ^ sh := by rw [← pow_add, Nat.sub_add_cancel hsh]
    have hlt := hf i (hi.trans_le hnm)
    rw [hpow] at hlt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hf_sh_96 : ∀ i < n, f i >>> sh < 2 ^ 96 := fun i hi =>
    (hf_sh_lt i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm_lt : (1 <<< (96 - sh)) - 1 < 2 ^ 96 := by
    rw [Nat.one_shiftLeft]
    have h1 : 1 ≤ 2 ^ (96 - sh) := Nat.one_le_two_pow
    have h2 : 2 ^ (96 - sh) ≤ 2 ^ 96 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold shiftFloor96
  change (w >>> sh) &&& maskHi = _
  rw [hmask, hw]
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < 96 * n
  · let i := p / 96
    let r := p % 96
    have hi : i < n := Nat.div_lt_of_lt_mul (by omega)
    have hr : r < 96 := Nat.mod_lt p h96
    have hp_eq : p = 96 * i + r := (Nat.div_add_mod p 96).symm
    rw [hp_eq, Nat.testBit_and, Nat.testBit_shiftRight,
      rep_bit 96 n _ i r h96 hm_lt hi hr,
      bit_word hf_sh_96 hi hr,
      Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hr_sh : r < 96 - sh
    · simp only [hr_sh, decide_true, Bool.and_true]
      have hsum_lt : r + sh < 96 := by omega
      have hadd_assoc : sh + (96 * i + r) = 96 * i + (r + sh) := by ring
      rw [hadd_assoc, bit_word hf (hi.trans_le hnm) hsum_lt, Nat.testBit_shiftRight, add_comm r sh]
    · simp only [hr_sh, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hf_sh_lt i hi).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · have hbig : 2 ^ (96 * n) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hrep_lt : rep 96 n ((1 <<< (96 - sh)) - 1) < 2 ^ (96 * n) := by
      rw [rep_eq 96 n _ h96]
      exact word_lt 96 n _ (fun _ _ => hm_lt)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (hrep_lt.trans_le hbig), Bool.and_false,
      Nat.testBit_lt_two_pow ((word_lt 96 n _ hf_sh_96).trans_le hbig)]

theorem shiftCeil96_word (sh n m : ℕ) (hsh : sh ≤ 96) (hnm : n ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 96)
    (hadd_lt : ∀ i < n, f i + (2 ^ sh - 1) < 2 ^ 96)
    (addMask maskHi w : ℕ)
    (hadd : addMask = rep 96 n ((1 <<< sh) - 1))
    (hmask : maskHi = rep 96 n ((1 <<< (96 - sh)) - 1))
    (hw : w = word (2 ^ 96) m f) :
    shiftCeil96 sh addMask maskHi w = word (2 ^ 96) n (fun i => (f i + (2 ^ sh - 1)) >>> sh) := by
  have h96 : (0 : ℕ) < 96 := by omega
  let f' (i : ℕ) : ℕ := if i < n then f i + (2 ^ sh - 1) else f i
  have hf'_lt : ∀ i < m, f' i < 2 ^ 96 := by
    intro i hi
    dsimp [f']
    split_ifs with h
    · exact hadd_lt i h
    · exact hf i hi
  have hsum_word : Nat.add w addMask = word (2 ^ 96) m f' := by
    change w + addMask = _
    rw [hw, hadd, rep_eq 96 n _ h96, Nat.one_shiftLeft,
      word_pad (2 ^ 96) n m (fun _ => 2 ^ sh - 1) hnm, word_add]
    apply word_congr
    intro i _
    dsimp [f']
    split_ifs <;> ring
  unfold shiftCeil96
  rw [hsum_word]
  have hfl := shiftFloor96_word sh n m hsh hnm f' hf'_lt maskHi (word (2 ^ 96) m f') hmask rfl
  unfold shiftFloor96 at hfl
  rw [hfl]
  apply word_congr
  intro i hi
  simp [f', hi]

theorem shiftFloor96_le (sh n m : ℕ) (hsh : sh ≤ 96) (hnm : n ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 96)
    (maskHi w : ℕ)
    (hmask : maskHi = rep 96 n ((1 <<< (96 - sh)) - 1))
    (hw : w = word (2 ^ 96) m f) :
    ∀ i < n,
      lane 96 i (shiftFloor96 sh maskHi w) = f i >>> sh ∧
      lane 96 i (shiftFloor96 sh maskHi w) * 2 ^ sh ≤ f i ∧
      f i < (lane 96 i (shiftFloor96 sh maskHi w) + 1) * 2 ^ sh ∧
      (lane 96 i (shiftFloor96 sh maskHi w) : ℝ) ≤ (f i : ℝ) / (2 ^ sh : ℝ) ∧
      (f i : ℝ) / (2 ^ sh : ℝ) - 1 < (lane 96 i (shiftFloor96 sh maskHi w) : ℝ) := by
  have hword := shiftFloor96_word sh n m hsh hnm f hf maskHi w hmask hw
  have hlt : ∀ i < n, f i >>> sh < 2 ^ 96 := by
    intro i hi
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self (f i) (2 ^ sh)).trans_lt (hf i (hi.trans_le hnm))
  intro i hi
  have hlane : lane 96 i (shiftFloor96 sh maskHi w) = f i >>> sh := by
    rw [hword, lane_word 96 n _ hlt hi]
  have h2pos : (0 : ℝ) < (2 ^ sh : ℝ) := by positivity
  have hdiv_le : (f i >>> sh) * 2 ^ sh ≤ f i := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self (f i) (2 ^ sh)
  have hlt_succ : f i < (f i >>> sh + 1) * 2 ^ sh := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul, one_mul, mul_comm (f i / 2 ^ sh) (2 ^ sh)]
    have hdm := Nat.div_add_mod (f i) (2 ^ sh)
    have hmod := Nat.mod_lt (f i) (Nat.two_pow_pos sh)
    omega
  refine ⟨hlane, hlane ▸ hdiv_le, hlane ▸ hlt_succ, ?_, ?_⟩
  · rw [hlane, le_div_iff₀ h2pos]
    exact_mod_cast hdiv_le
  · rw [hlane, sub_lt_iff_lt_add, div_lt_iff₀ h2pos]
    exact_mod_cast hlt_succ

theorem shiftCeil96_ge (sh n m : ℕ) (hsh : sh ≤ 96) (hnm : n ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 96)
    (hadd_lt : ∀ i < n, f i + (2 ^ sh - 1) < 2 ^ 96)
    (addMask maskHi w : ℕ)
    (hadd : addMask = rep 96 n ((1 <<< sh) - 1))
    (hmask : maskHi = rep 96 n ((1 <<< (96 - sh)) - 1))
    (hw : w = word (2 ^ 96) m f) :
    ∀ i < n,
      lane 96 i (shiftCeil96 sh addMask maskHi w) = (f i + (2 ^ sh - 1)) >>> sh ∧
      f i ≤ lane 96 i (shiftCeil96 sh addMask maskHi w) * 2 ^ sh ∧
      lane 96 i (shiftCeil96 sh addMask maskHi w) * 2 ^ sh < f i + 2 ^ sh ∧
      (f i : ℝ) / (2 ^ sh : ℝ) ≤ (lane 96 i (shiftCeil96 sh addMask maskHi w) : ℝ) ∧
      (lane 96 i (shiftCeil96 sh addMask maskHi w) : ℝ) < (f i : ℝ) / (2 ^ sh : ℝ) + 1 := by
  have hword := shiftCeil96_word sh n m hsh hnm f hf hadd_lt addMask maskHi w hadd hmask hw
  have hlt : ∀ i < n, (f i + (2 ^ sh - 1)) >>> sh < 2 ^ 96 := by
    intro i hi
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ (2 ^ sh)).trans_lt (hadd_lt i hi)
  intro i hi
  have hlane : lane 96 i (shiftCeil96 sh addMask maskHi w) = (f i + (2 ^ sh - 1)) >>> sh := by
    rw [hword, lane_word 96 n _ hlt hi]
  have h2pos_nat : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have h2pos : (0 : ℝ) < (2 ^ sh : ℝ) := by positivity
  have hle_mul : f i ≤ ((f i + (2 ^ sh - 1)) >>> sh) * 2 ^ sh := by
    rw [Nat.shiftRight_eq_div_pow, mul_comm _ (2 ^ sh)]
    have hdm := Nat.div_add_mod (f i + (2 ^ sh - 1)) (2 ^ sh)
    have hmod := Nat.mod_lt (f i + (2 ^ sh - 1)) h2pos_nat
    omega
  have hmul_lt : ((f i + (2 ^ sh - 1)) >>> sh) * 2 ^ sh < f i + 2 ^ sh := by
    rw [Nat.shiftRight_eq_div_pow]
    have hle := Nat.div_mul_le_self (f i + (2 ^ sh - 1)) (2 ^ sh)
    omega
  refine ⟨hlane, hlane ▸ hle_mul, hlane ▸ hmul_lt, ?_, ?_⟩
  · rw [hlane, div_le_iff₀ h2pos]
    exact_mod_cast hle_mul
  · rw [hlane]
    have h1 : ((f i + (2 ^ sh - 1)) >>> sh : ℝ) * (2 ^ sh : ℝ) < (f i : ℝ) + (2 ^ sh : ℝ) := by
      exact_mod_cast hmul_lt
    have h1d : ((f i + (2 ^ sh - 1)) >>> sh : ℝ) < ((f i : ℝ) + (2 ^ sh : ℝ)) / (2 ^ sh : ℝ) :=
      (lt_div_iff₀ h2pos).mpr h1
    have hdiv : ((f i : ℝ) + (2 ^ sh : ℝ)) / (2 ^ sh : ℝ) = (f i : ℝ) / (2 ^ sh : ℝ) + 1 := by
      field_simp [h2pos.ne']
    linarith

def fuseBiased60 (bias60Mask oddSum96 evenSum96 : ℕ) : ℕ :=
  Nat.sub (Nat.add bias60Mask oddSum96) evenSum96

theorem fuseBiased60_sound (n : ℕ) (odd even : ℕ → ℕ)
    (bias60Mask oddSum96 evenSum96 : ℕ)
    (hbias : bias60Mask = rep 96 n (1 <<< 59))
    (hodd : oddSum96 = word (2 ^ 96) n odd)
    (heven : evenSum96 = word (2 ^ 96) n even)
    (_hodd_lt : ∀ i < n, odd i < 2 ^ 95)
    (hcheck : ∀ i < n, even i ≤ 2 ^ 59 + odd i ∧ 2 ^ 59 + odd i - even i < 2 ^ 60) :
    fuseBiased60 bias60Mask oddSum96 evenSum96 =
      word (2 ^ 96) n (fun i => 2 ^ 59 + odd i - even i) ∧
    (∀ i < n,
      lane 96 i (fuseBiased60 bias60Mask oddSum96 evenSum96) = 2 ^ 59 + odd i - even i ∧
      lane 96 i (fuseBiased60 bias60Mask oddSum96 evenSum96) < 2 ^ 60 ∧
      ((lane 96 i (fuseBiased60 bias60Mask oddSum96 evenSum96) : ℤ) - (2 ^ 59 : ℤ)) =
        (odd i : ℤ) - (even i : ℤ)) := by
  have h96 : (0 : ℕ) < 96 := by omega
  have hsum_word : bias60Mask + oddSum96 = word (2 ^ 96) n (fun i => 2 ^ 59 + odd i) := by
    rw [hbias, hodd, rep_eq 96 n _ h96, Nat.one_shiftLeft, word_add]
  have hsub_word : fuseBiased60 bias60Mask oddSum96 evenSum96 =
      word (2 ^ 96) n (fun i => 2 ^ 59 + odd i - even i) := by
    unfold fuseBiased60
    change (bias60Mask + oddSum96) - evenSum96 = _
    rw [hsum_word, heven, word_sub (2 ^ 96) n _ _ (fun i hi => (hcheck i hi).1)]
  have hlt96 : ∀ i < n, 2 ^ 59 + odd i - even i < 2 ^ 96 := by
    intro i hi
    have h60 := (hcheck i hi).2
    have h60_96 : (2 ^ 60 : ℕ) ≤ 2 ^ 96 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hsub_word, fun i hi => ?_⟩
  have hlane : lane 96 i (fuseBiased60 bias60Mask oddSum96 evenSum96) = 2 ^ 59 + odd i - even i := by
    rw [hsub_word, lane_word 96 n _ hlt96 hi]
  have hlt60 : lane 96 i (fuseBiased60 bias60Mask oddSum96 evenSum96) < 2 ^ 60 := by
    rw [hlane]
    exact (hcheck i hi).2
  have hsub_z : ((lane 96 i (fuseBiased60 bias60Mask oddSum96 evenSum96) : ℤ) - (2 ^ 59 : ℤ)) =
      (odd i : ℤ) - (even i : ℤ) := by
    rw [hlane]
    have huf := (hcheck i hi).1
    zify [huf]
    ring
  exact ⟨hlane, hlt60, hsub_z⟩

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
    ∀ g < 2 ^ logG, blockPack w d f (2 * g) < 2 ^ (w * 2 ^ d) := fun g _ =>
  blockPack_lt w d f (2 * g) (fun i hi => hf i (by
    calc
      i < (2 * g + 1) * 2 ^ d := hi
      _ ≤ (2 * 2 ^ logG) * 2 ^ d := by apply Nat.mul_le_mul_right; omega
      _ = 2 ^ logG * (2 * 2 ^ d) := by ring
      _ = 2 ^ logG * 2 ^ (d + 1) := by rw [pow_succ']
      _ = 2 ^ (logG + (d + 1)) := by rw [← pow_add]))

theorem blockPack_odd_lt (w d logG : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + (d + 1)), f i < 2 ^ w) :
    ∀ g < 2 ^ logG, blockPack w d f (2 * g + 1) < 2 ^ (w * 2 ^ d) := fun g _ =>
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

def masks96to60 (d : ℕ) : List ℕ := mkMasks 96 60 d 0
def compact96to60 (d : ℕ) (ms : List ℕ) (x : ℕ) : ℕ := compactM 96 60 d ms x

theorem compact96to60_sound (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ d, f i < 2 ^ 60) :
    compact96to60 d (masks96to60 d) (word (2 ^ 96) (2 ^ d) f) = word (2 ^ 60) (2 ^ d) f :=
  compactM_word 96 60 d (by norm_num) (by norm_num) f hf

noncomputable def ramp6 (U u : ℝ) : ℝ :=
  (max 0 (U - u) - max 0 (U - 6 - u)) / 6

noncomputable def upsample (s : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % s = 0 then w (m / s) else 0

theorem ramp6_step_int (U m : ℤ) :
    ramp6 ((U + 1 : ℤ) : ℝ) (m : ℝ) - ramp6 (U : ℝ) (m : ℝ) =
      if U - 5 ≤ m ∧ m ≤ U then (1 : ℝ) / 6 else 0 := by
  unfold ramp6
  push_cast
  by_cases h1 : m ≤ U - 6
  · have hm1 : (m : ℝ) ≤ (U : ℝ) - 6 := by exact_mod_cast h1
    have hnot : ¬ (U - 5 ≤ m ∧ m ≤ U) := by omega
    rw [ite_eq_right hnot,
      max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · by_cases h2 : m ≤ U
    · have hmem : U - 5 ≤ m ∧ m ≤ U := by omega
      have hm1 : (U : ℝ) - 6 ≤ (m : ℝ) := by exact_mod_cast show U - 6 ≤ m by omega
      have hm2 : (m : ℝ) ≤ (U : ℝ) := by exact_mod_cast h2
      have hm3 : (U : ℝ) + 1 - 6 ≤ (m : ℝ) := by exact_mod_cast show U + 1 - 6 ≤ m by omega
      rw [ite_eq_left hmem,
        max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · have hnot : ¬ (U - 5 ≤ m ∧ m ≤ U) := by omega
      have hm1 : (U : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast show U + 1 ≤ m by omega
      rw [ite_eq_right hnot,
        max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

def shortAt (shortBase : ℤ) (deltaAt : ℕ → ℕ) (r : ℕ) : ℤ :=
  shortBase + ((∑ v ∈ range r, deltaAt v : ℕ) : ℤ) - ((r * 2 ^ 59 : ℕ) : ℤ)

theorem shortAt_telescope (shortBase : ℤ) (deltaAt : ℕ → ℕ) (r0 u : ℕ) :
    shortAt shortBase deltaAt (r0 + u) =
      shortAt shortBase deltaAt r0 +
        ((∑ v ∈ range u, deltaAt (r0 + v) : ℕ) : ℤ) - ((u * 2 ^ 59 : ℕ) : ℤ) := by
  induction u with
  | zero => simp [shortAt]
  | succ m ih =>
    unfold shortAt at ih ⊢
    rw [show r0 + (m + 1) = (r0 + m) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast at ih ⊢
    linarith

theorem deltaNet_telescope_lower_bound
    (M nGrid : ℕ) (hM : 0 < M)
    (gridU : ℕ → ℕ)
    (shortRamp R_cert : ℕ → ℝ)
    (shortBase : ℤ)
    (oddAt evenAt deltaAt : ℕ → ℕ)
    (h_base : (shortBase : ℝ) ≤ (840 * (M : ℝ)) * R_cert (gridU 0))
    (h_delta : ∀ v < nGrid,
      deltaAt v = 2 ^ 59 + oddAt v - evenAt v ∧
      evenAt v ≤ 2 ^ 59 + oddAt v ∧
      2 ^ 59 + oddAt v - evenAt v < 2 ^ 60)
    (h_step : ∀ v < nGrid,
      ((oddAt v : ℝ) - (evenAt v : ℝ)) ≤
        (840 * (M : ℝ)) * (R_cert (gridU (v + 1)) - R_cert (gridU v)))
    (h_cert : ∀ r ≤ nGrid, R_cert (gridU r) ≤ shortRamp (gridU r)) :
    ∀ r ≤ nGrid,
      (shortAt shortBase deltaAt r : ℝ) ≤ (840 * (M : ℝ)) * R_cert (gridU r) ∧
      (shortAt shortBase deltaAt r : ℝ) / ((840 : ℝ) * (M : ℝ)) ≤ shortRamp (gridU r) := by
  have h840M_pos : (0 : ℝ) < (840 : ℝ) * (M : ℝ) := by positivity
  have htele : ∀ r ≤ nGrid,
      (shortAt shortBase deltaAt r : ℝ) ≤ (840 * (M : ℝ)) * R_cert (gridU r) := by
    intro r hr
    induction r with
    | zero =>
      simpa [shortAt] using h_base
    | succ r ih =>
      have hr_lt : r < nGrid := by omega
      have ih' := ih (by omega)
      obtain ⟨hd_eq, hd_uf, _⟩ := h_delta r hr_lt
      have hs := h_step r hr_lt
      have hsucc : (shortAt shortBase deltaAt (r + 1) : ℝ) =
          (shortAt shortBase deltaAt r : ℝ) + ((oddAt r : ℝ) - (evenAt r : ℝ)) := by
        unfold shortAt
        rw [Finset.sum_range_succ, hd_eq]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        rw [Nat.cast_sub hd_uf, Nat.cast_add]
        push_cast
        ring
      linarith
  intro r hr
  have h1 := htele r hr
  have h2 : (shortAt shortBase deltaAt r : ℝ) / ((840 : ℝ) * (M : ℝ)) ≤ shortRamp (gridU r) := by
    exact ((div_le_iff₀ h840M_pos).mpr (by linarith)).trans (h_cert r hr)
  exact ⟨h1, h2⟩

end T784G4.Stage2.FusionBridge
