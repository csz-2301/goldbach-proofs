import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M03DeMoivreJensen

namespace T784G4.Stage1.SwarSound

open Finset

def word (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * b ^ i

def lane (w i x : ℕ) : ℕ :=
  (x >>> (w * i)) % (2 ^ w)

theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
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

theorem word_lt (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    word (2 ^ w) n f < 2 ^ (w * n) := by
  rw [pow_mul]
  exact word_bound (2 ^ w) n f hf

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp [word, Finset.mul_sum, mul_assoc]

theorem word_mul_right (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp only [word, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (hle : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  apply word_congr
  intro i hi
  have := hle i hi
  omega

theorem word_zero (b n : ℕ) {f : ℕ → ℕ} (h : ∀ i < n, f i = 0) : word b n f = 0 := by
  unfold word
  exact Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), zero_mul]

theorem word_pad {b N M : ℕ} (hNM : N ≤ M) (f : ℕ → ℕ) :
    word b N f = word b M (fun i => if i < N then f i else 0) := by
  have heq : M = N + (M - N) := by omega
  rw [heq, word_split]
  have h1 : word b N f = word b N (fun i => if i < N then f i else 0) :=
    word_congr fun i hi => by simp [hi]
  have h2 : word b (M - N) (fun j => if N + j < N then f (N + j) else 0) = 0 :=
    word_zero b (M - N) fun j _ => by simp
  rw [h1, h2, Nat.mul_zero, Nat.add_zero]

theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b)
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

theorem word_repack (s m n : ℕ) (f : ℕ → ℕ) :
    word (2 ^ s) (m * n) f =
      word (2 ^ (s * m)) n (fun i => word (2 ^ s) m (fun r => f (m * i + r))) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [Nat.mul_succ, word_split, ih]
    have hpow : (2 ^ s) ^ (m * n) = (2 ^ (s * m)) ^ n := by
      rw [← pow_mul, ← pow_mul, mul_assoc]
    rw [hpow, mul_comm ((2 ^ (s * m)) ^ n) _]
    symm
    unfold word
    rw [Finset.sum_range_succ]

theorem word_shr_one (s m : ℕ) (f : ℕ → ℕ) (hf : ∀ j < m, f j < 2 ^ s) :
    word (2 ^ s) m f >>> s = word (2 ^ s) m (fun j => if j + 1 < m then f (j + 1) else 0) := by
  cases m with
  | zero => simp [word]
  | succ m =>
    rw [show m + 1 = 1 + m by omega, word_split, Nat.shiftRight_eq_div_pow]
    have h0 : word (2 ^ s) 1 f = f 0 := by simp [word]
    have h0_lt : f 0 < 2 ^ s := hf 0 (by omega)
    rw [h0, pow_one, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt h0_lt, zero_add]
    rw [word_pad (b := 2 ^ s) (N := m) (M := 1 + m) (by omega)]
    apply word_congr
    intro j _
    by_cases hj : j < m
    · simp [hj, Nat.add_comm]
    · have hj' : ¬ (j + 1 < 1 + m) := by omega
      simp [hj, hj']

theorem testBit_add_two_pow_mul_of_lt {a b k j : ℕ} (_ha : a < 2 ^ k) (hj : j < k) :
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

theorem testBit_add_two_pow_mul_of_ge {a b k j : ℕ} (ha : a < 2 ^ k) (hj : k ≤ j) :
    (a + 2 ^ k * b).testBit j = b.testBit (j - k) := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem or_shiftLeft_eq_add {a b s : ℕ} (ha : a < 2 ^ s) :
    a ||| (b <<< s) = a + 2 ^ s * b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j < s
  · have hge : ¬ (s ≤ j) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    exact (testBit_add_two_pow_mul_of_lt ha hj).symm
  · have hge : s ≤ j := by omega
    have ha_bit : a.testBit j = false :=
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    simp only [hge, decide_true, Bool.true_and, ha_bit, Bool.false_or]
    exact (testBit_add_two_pow_mul_of_ge ha hge).symm

def repPow (stride val : ℕ) : ℕ → ℕ
  | 0 => val
  | k + 1 =>
      let x := repPow stride val k
      x ||| (x <<< (stride <<< k))

theorem repPow_eq_word (stride val k : ℕ) (hval : val < 2 ^ stride) :
    repPow stride val k = word (2 ^ stride) (2 ^ k) (fun _ => val) := by
  induction k with
  | zero => simp [repPow, word]
  | succ k ih =>
    simp only [repPow, ih]
    have hlt : word (2 ^ stride) (2 ^ k) (fun _ => val) < 2 ^ (stride * 2 ^ k) :=
      word_lt stride (2 ^ k) (fun _ => val) (fun _ _ => hval)
    have hsh : stride <<< k = stride * 2 ^ k := Nat.shiftLeft_eq stride k
    rw [hsh, or_shiftLeft_eq_add hlt, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega,
      word_split, pow_mul]

def swarCntMomStep (k mask : ℕ) (cp : ℕ × ℕ) : ℕ × ℕ :=
  let shift := (1 : ℕ) <<< k
  let chi := (cp.1 >>> shift) &&& mask
  ((cp.1 &&& mask) + chi, ((cp.2 + (cp.2 >>> shift)) &&& mask) + (chi <<< k))

def swar128CntMomRow (m1 m2 m4 m8 m16 m32 m64 w : ℕ) : ℕ × ℕ :=
  let hi0 := (w >>> 1) &&& m1
  let s1 := ((w &&& m1) + hi0, hi0)
  let s2 := swarCntMomStep 1 m2 s1
  let s3 := swarCntMomStep 2 m4 s2
  let s4 := swarCntMomStep 3 m8 s3
  let s5 := swarCntMomStep 4 m16 s4
  let s6 := swarCntMomStep 5 m32 s5
  swarCntMomStep 6 m64 s6

structure Swar64Ctx where
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  m16 : ℕ
  m32 : ℕ

structure Swar128Ctx where
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  m16 : ℕ
  m32 : ℕ
  m64 : ℕ

def mkSwar128Ctx (logL : ℕ) : Swar128Ctx :=
  { m1 := repPow 64 0x5555555555555555 (logL + 1),
    m2 := repPow 64 0x3333333333333333 (logL + 1),
    m4 := repPow 64 0x0f0f0f0f0f0f0f0f (logL + 1),
    m8 := repPow 64 0x00ff00ff00ff00ff (logL + 1),
    m16 := repPow 64 0x0000ffff0000ffff (logL + 1),
    m32 := repPow 64 0x00000000ffffffff (logL + 1),
    m64 := repPow 128 0x0000000000000000ffffffffffffffff logL }

def swar128CntMomRowCtx (ctx : Swar128Ctx) (w : ℕ) : ℕ × ℕ :=
  swar128CntMomRow ctx.m1 ctx.m2 ctx.m4 ctx.m8 ctx.m16 ctx.m32 ctx.m64 w

theorem swarCntMomStep_zero (m w : ℕ) :
    swarCntMomStep 0 m (w, 0) = ((w &&& m) + ((w >>> 1) &&& m), (w >>> 1) &&& m) := by
  simp [swarCntMomStep]

theorem swarCntMomStep_word (k n M : ℕ) (hnM : n ≤ M)
    (cf pf : ℕ → ℕ)
    (hcf : ∀ j < 2 * n, cf j < 2 ^ (2 ^ k))
    (hpf : ∀ j < 2 * n, pf j < 2 ^ (2 ^ k))
    (hpf_sum : ∀ j, j + 1 < 2 * n → pf j + pf (j + 1) < 2 ^ (2 ^ k))
    (mask : ℕ)
    (hmask : mask = word (2 ^ (2 * 2 ^ k)) M (fun _ => 2 ^ (2 ^ k) - 1)) :
    let S := 2 ^ k
    let c := word (2 ^ S) (2 * n) cf
    let p := word (2 ^ S) (2 * n) pf
    swarCntMomStep k mask (c, p) =
      (word (2 ^ (2 * S)) n (fun i => cf (2 * i) + cf (2 * i + 1)),
       word (2 ^ (2 * S)) n (fun i => pf (2 * i) + pf (2 * i + 1) + S * cf (2 * i + 1))) := by
  intro S c p
  have hS_pos : 0 < S := Nat.two_pow_pos k
  have h2S_pos : 0 < 2 * S := by omega
  have hmask_lt : ∀ i < M, (2 ^ S - 1) < 2 ^ (2 * S) := fun _ _ => by
    have hpow : 2 ^ S ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpos : 0 < 2 ^ S := Nat.two_pow_pos S
    omega
  have hc_repack : c = word (2 ^ (2 * S)) M
      (fun i => if i < n then cf (2 * i) + 2 ^ S * cf (2 * i + 1) else 0) := by
    dsimp [c]
    rw [word_repack S 2 n cf, show S * 2 = 2 * S by ring, word_pad hnM]
    refine word_congr fun i _ => ?_
    split_ifs
    · simp [word, Finset.sum_range_succ, pow_zero, pow_one, mul_comm]
    · rfl
  have hc_pair_lt : ∀ i < M,
      (if i < n then cf (2 * i) + 2 ^ S * cf (2 * i + 1) else 0) < 2 ^ (2 * S) := by
    intro i _
    split_ifs with hi
    · have h1 := hcf (2 * i) (by omega)
      have h2 := hcf (2 * i + 1) (by omega)
      have hpow : 2 ^ (2 * S) = 2 ^ S * 2 ^ S := by
        rw [← pow_add]; congr 1; omega
      nlinarith
    · exact Nat.two_pow_pos (2 * S)
  have hclo : c &&& mask = word (2 ^ (2 * S)) n (fun i => cf (2 * i)) := by
    rw [hc_repack, hmask, word_and h2S_pos _ _ hc_pair_lt hmask_lt]
    rw [word_pad hnM]
    refine word_congr fun i _ => ?_
    split_ifs with hi
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hcf (2 * i) (by omega))]
    · simp
  have hc_shr : c >>> S = word (2 ^ (2 * S)) M
      (fun i => if i < n then
        cf (2 * i + 1) + 2 ^ S * (if 2 * i + 2 < 2 * n then cf (2 * i + 2) else 0) else 0) := by
    dsimp [c]
    rw [word_shr_one S (2 * n) cf hcf, word_repack S 2 n _, show S * 2 = 2 * S by ring,
      word_pad hnM]
    refine word_congr fun i _ => ?_
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left hi]
      unfold word
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add, Nat.add_zero, pow_zero, pow_one, mul_one]
      have h2i1 : 2 * i + 1 < 2 * n := by omega
      rw [ite_eq_left h2i1]
      have h2i2_eq : 2 * i + 1 + 1 = 2 * i + 2 := by omega
      rw [h2i2_eq]
      by_cases h2i2 : 2 * i + 2 < 2 * n
      · rw [ite_eq_left h2i2, mul_comm (cf (2 * i + 2)) (2 ^ S)]
      · rw [ite_eq_right h2i2, zero_mul, mul_zero]
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hc_shr_lt : ∀ i < M,
      (if i < n then
        cf (2 * i + 1) + 2 ^ S * (if 2 * i + 2 < 2 * n then cf (2 * i + 2) else 0) else 0) <
        2 ^ (2 * S) := by
    intro i _
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      by_cases h2 : 2 * i + 2 < 2 * n
      · rw [ite_eq_left h2]
        have h1 := hcf (2 * i + 1) (by omega)
        have h2' := hcf (2 * i + 2) h2
        have hpow : 2 ^ (2 * S) = 2 ^ S * 2 ^ S := by rw [← pow_add]; congr 1; omega
        nlinarith
      · rw [ite_eq_right h2, mul_zero, add_zero]
        have h1 := hcf (2 * i + 1) (by omega)
        have hpow : 2 ^ S ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact lt_of_lt_of_le h1 hpow
    · rw [ite_eq_right hi]
      exact Nat.two_pow_pos (2 * S)
  have hchi : (c >>> S) &&& mask = word (2 ^ (2 * S)) n (fun i => cf (2 * i + 1)) := by
    rw [hc_shr, hmask, word_and h2S_pos _ _ hc_shr_lt hmask_lt]
    rw [word_pad hnM]
    refine word_congr fun i _ => ?_
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left hi, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hcf (2 * i + 1) (by omega))]
    · rw [ite_eq_right hi, ite_eq_right hi, Nat.zero_and]
  have hp_sum_lt : ∀ j < 2 * n, pf j + (if j + 1 < 2 * n then pf (j + 1) else 0) < 2 ^ S := by
    intro j hj
    split_ifs with hj1
    · exact hpf_sum j hj1
    · rw [Nat.add_zero]; exact hpf j hj
  let pf' := fun j => pf j + (if j + 1 < 2 * n then pf (j + 1) else 0)
  have hp_sum_word : p + (p >>> S) = word (2 ^ (2 * S)) M
      (fun i => if i < n then pf' (2 * i) + 2 ^ S * pf' (2 * i + 1) else 0) := by
    dsimp [p]
    rw [word_shr_one S (2 * n) pf hpf, word_add, word_repack S 2 n pf',
      show S * 2 = 2 * S by ring, word_pad hnM]
    refine word_congr fun i _ => ?_
    split_ifs
    · simp [word, Finset.sum_range_succ, pow_zero, pow_one, mul_comm]
    · rfl
  have hp_sum_pair_lt : ∀ i < M,
      (if i < n then pf' (2 * i) + 2 ^ S * pf' (2 * i + 1) else 0) < 2 ^ (2 * S) := by
    intro i _
    split_ifs with hi
    · have h1 : pf' (2 * i) < 2 ^ S := hp_sum_lt (2 * i) (by omega)
      have h2 : pf' (2 * i + 1) < 2 ^ S := hp_sum_lt (2 * i + 1) (by omega)
      have hpow : 2 ^ (2 * S) = 2 ^ S * 2 ^ S := by rw [← pow_add]; congr 1; omega
      nlinarith
    · exact Nat.two_pow_pos (2 * S)
  have hp_and : (p + (p >>> S)) &&& mask =
      word (2 ^ (2 * S)) n (fun i => pf (2 * i) + pf (2 * i + 1)) := by
    rw [hp_sum_word, hmask, word_and h2S_pos _ _ hp_sum_pair_lt hmask_lt, word_pad hnM]
    refine word_congr fun i _ => ?_
    split_ifs with hi
    · have h1 : pf' (2 * i) < 2 ^ S := hp_sum_lt (2 * i) (by omega)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      have h2i1 : 2 * i + 1 < 2 * n := by omega
      simp [pf', h2i1]
    · simp
  have hshift : (1 : ℕ) <<< k = S := by rw [Nat.one_shiftLeft]
  unfold swarCntMomStep
  dsimp only
  rw [hshift, hclo, hchi, hp_and, Nat.shiftLeft_eq, word_add, word_mul_right, word_add]
  congr 1
  refine word_congr fun i _ => ?_
  dsimp [S]; ring

theorem two_pow_mul_sub_one_lt {k : ℕ} : 2 ^ k * (2 ^ k - 1) < 2 ^ (2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      cases k' with
      | zero => decide
      | succ m =>
        set x := 2 ^ (m + 2)
        have h2x : 4 ≤ x := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hx16 : 16 ≤ 2 ^ x := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide : 0 < 2) h2x
        have hpow : 2 ^ (2 ^ (m + 3)) = 2 ^ x * 2 ^ x := by
          rw [← pow_add]; congr 1; rw [pow_succ]; omega
        have hsq : 2 ^ (m + 3) * (2 ^ (m + 3) - 1) = 4 * (x * (x - 1)) + 2 * x := by
          have h2k : 2 ^ (m + 3) = 2 * x := by rw [pow_succ]; omega
          rw [h2k]
          set y := x - 1
          have hxy : x = y + 1 := by omega
          rw [hxy]
          have hsub : 2 * (y + 1) - 1 = 2 * y + 1 := by omega
          rw [hsub]
          ring
        have hlt_pow : x < 2 ^ x := by
          have : x ≤ x * (x - 1) := Nat.le_mul_of_pos_right x (by omega)
          omega
        rw [hpow, hsq]
        have h46 : 4 * (x * (x - 1)) + 2 * x < 6 * 2 ^ x := by omega
        have h6 : 6 * 2 ^ x ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul_right _ (by omega)
        omega

theorem bit_sum_le_pow (S : ℕ) (f : ℕ → Bool) :
    (∑ b ∈ Finset.range S, if f b then 1 else 0) ≤ S := by
  calc ∑ b ∈ Finset.range S, (if f b then 1 else 0)
      ≤ ∑ _b ∈ Finset.range S, 1 := Finset.sum_le_sum fun b _ => by split_ifs <;> omega
    _ = S := by simp

theorem mom_sum_le (S : ℕ) (f : ℕ → Bool) :
    2 * (∑ b ∈ Finset.range S, if f b then b else 0) ≤ S * (S - 1) := by
  cases S with
  | zero => simp
  | succ S =>
    have h1 : ∑ b ∈ Finset.range (S + 1), (if f b then b else 0) ≤ ∑ b ∈ Finset.range (S + 1), b :=
      Finset.sum_le_sum fun b _ => by split_ifs <;> omega
    have h2 : 2 * (∑ b ∈ Finset.range (S + 1), b) = (S + 1) * S := by
      clear h1 f
      induction S with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hsub : S + 1 - 1 = S := by omega
    rw [hsub]
    omega

theorem two_pow_le_two_pow_two_pow (k : ℕ) : 2 ^ k < 2 ^ (2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [← pow_add]; congr 1; rw [pow_succ]; omega
    rw [hpow, pow_succ]
    have hge2 : 2 ≤ 2 ^ (2 ^ k) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide : 0 < 2) Nat.one_le_two_pow
    nlinarith

theorem swar_step_invariant (logW L N k : ℕ) (hk : k < logW)
    (hLN : L ≤ N) (wf : ℕ → ℕ) (_hwf : ∀ i < L, wf i < 2 ^ (2 ^ logW)) :
    let m := 2 ^ (logW - (k + 1)) * L
    let M := 2 ^ (logW - (k + 1)) * N
    let S := 2 ^ k
    let cf := fun j => ∑ b ∈ Finset.range S,
      if (wf (j / (2 ^ (logW - k)))).testBit (S * (j % (2 ^ (logW - k))) + b) then 1 else 0
    let pf := fun j => ∑ b ∈ Finset.range S,
      if (wf (j / (2 ^ (logW - k)))).testBit (S * (j % (2 ^ (logW - k))) + b) then b else 0
    let cf' := fun i => ∑ b ∈ Finset.range (2 * S),
      if (wf (i / (2 ^ (logW - (k + 1))))).testBit (2 * S * (i % (2 ^ (logW - (k + 1)))) + b) then 1 else 0
    let pf' := fun i => ∑ b ∈ Finset.range (2 * S),
      if (wf (i / (2 ^ (logW - (k + 1))))).testBit (2 * S * (i % (2 ^ (logW - (k + 1)))) + b) then b else 0
    ∀ (mask : ℕ), mask = word (2 ^ (2 * S)) M (fun _ => 2 ^ S - 1) →
      swarCntMomStep k mask (word (2 ^ S) (2 * m) cf, word (2 ^ S) (2 * m) pf) =
        (word (2 ^ (2 * S)) m cf', word (2 ^ (2 * S)) m pf') := by
  intro m M S cf pf cf' pf' mask hmask
  have hmM : m ≤ M := Nat.mul_le_mul_left _ hLN
  have hcf_lt : ∀ j < 2 * m, cf j < 2 ^ S := fun j _ => by
    have hle := bit_sum_le_pow S (fun b => (wf (j / (2 ^ (logW - k)))).testBit (S * (j % (2 ^ (logW - k))) + b))
    have hlt := two_pow_le_two_pow_two_pow k
    exact lt_of_le_of_lt hle hlt
  have hpf_lt : ∀ j < 2 * m, pf j < 2 ^ S := fun j _ => by
    have hle := mom_sum_le S (fun b => (wf (j / (2 ^ (logW - k)))).testBit (S * (j % (2 ^ (logW - k))) + b))
    have hlt : 2 ^ k * (2 ^ k - 1) < 2 ^ (2 ^ k) := two_pow_mul_sub_one_lt
    change 2 * pf j ≤ 2 ^ k * (2 ^ k - 1) at hle
    dsimp [S]
    omega
  have hpf_sum : ∀ j, j + 1 < 2 * m → pf j + pf (j + 1) < 2 ^ S := fun j _ => by
    have h1 := mom_sum_le S (fun b => (wf (j / (2 ^ (logW - k)))).testBit (S * (j % (2 ^ (logW - k))) + b))
    have h2 := mom_sum_le S (fun b => (wf ((j + 1) / (2 ^ (logW - k)))).testBit (S * ((j + 1) % (2 ^ (logW - k))) + b))
    have hlt : 2 ^ k * (2 ^ k - 1) < 2 ^ (2 ^ k) := two_pow_mul_sub_one_lt
    change 2 * pf j ≤ 2 ^ k * (2 ^ k - 1) at h1
    change 2 * pf (j + 1) ≤ 2 ^ k * (2 ^ k - 1) at h2
    dsimp [S]
    omega
  rw [swarCntMomStep_word k m M hmM cf pf hcf_lt hpf_lt hpf_sum mask hmask]
  have hpow_rel : 2 ^ (logW - k) = 2 * 2 ^ (logW - (k + 1)) := by
    rw [show logW - k = (logW - (k + 1)) + 1 by omega, pow_succ, mul_comm]
  have hidx_even : ∀ i, (2 * i) / (2 ^ (logW - k)) = i / (2 ^ (logW - (k + 1))) ∧
      (2 * i) % (2 ^ (logW - k)) = 2 * (i % (2 ^ (logW - (k + 1)))) := fun i => by
    rw [hpow_rel, Nat.mul_div_mul_left _ _ (by decide : 0 < 2),
      Nat.mul_mod_mul_left]
    exact ⟨rfl, rfl⟩
  have hidx_odd : ∀ i, (2 * i + 1) / (2 ^ (logW - k)) = i / (2 ^ (logW - (k + 1))) ∧
      (2 * i + 1) % (2 ^ (logW - k)) = 2 * (i % (2 ^ (logW - (k + 1)))) + 1 := fun i => by
    have hpos : 0 < 2 ^ (logW - (k + 1)) := Nat.two_pow_pos _
    set q := i / 2 ^ (logW - (k + 1))
    set r := i % 2 ^ (logW - (k + 1))
    have hd : 2 ^ (logW - (k + 1)) * q + r = i := Nat.div_add_mod i (2 ^ (logW - (k + 1)))
    have hr : r < 2 ^ (logW - (k + 1)) := Nat.mod_lt i hpos
    have heq : 2 * i + 1 = (2 * 2 ^ (logW - (k + 1))) * q + (2 * r + 1) := by
      calc 2 * i + 1 = 2 * (2 ^ (logW - (k + 1)) * q + r) + 1 := by rw [hd]
        _ = (2 * 2 ^ (logW - (k + 1))) * q + (2 * r + 1) := by ring
    have h1 : (2 * i + 1) / 2 ^ (logW - k) = q := by
      rw [hpow_rel, heq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have h2 : (2 * i + 1) % 2 ^ (logW - k) = 2 * r + 1 := by
      rw [hpow_rel, heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨h1, h2⟩
  congr 1
  · refine word_congr fun i _ => ?_
    dsimp [cf, cf']
    rw [(hidx_even i).1, (hidx_even i).2, (hidx_odd i).1, (hidx_odd i).2]
    rw [show 2 * S = S + S by omega, Finset.sum_range_add, show S + S = 2 * S by omega]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      have heq : S * (2 * (i % 2 ^ (logW - (k + 1)))) + b =
          2 * S * (i % 2 ^ (logW - (k + 1))) + b := by ring
      rw [heq]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have heq : S * (2 * (i % 2 ^ (logW - (k + 1))) + 1) + b =
          2 * S * (i % 2 ^ (logW - (k + 1))) + (S + b) := by ring
      rw [heq]
  · refine word_congr fun i _ => ?_
    dsimp [pf, pf', cf]
    rw [(hidx_even i).1, (hidx_even i).2, (hidx_odd i).1, (hidx_odd i).2]
    rw [show 2 * S = S + S by omega, Finset.sum_range_add, show S + S = 2 * S by omega]
    have hodd_split :
        (∑ b ∈ Finset.range S,
          if (wf (i / 2 ^ (logW - (k + 1)))).testBit (2 * S * (i % 2 ^ (logW - (k + 1))) + (S + b)) then
            S + b else 0) =
        (∑ b ∈ Finset.range S,
          if (wf (i / 2 ^ (logW - (k + 1)))).testBit (S * (2 * (i % 2 ^ (logW - (k + 1))) + 1) + b) then
            b else 0) +
        S * (∑ b ∈ Finset.range S,
          if (wf (i / 2 ^ (logW - (k + 1)))).testBit (S * (2 * (i % 2 ^ (logW - (k + 1))) + 1) + b) then
            1 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : S * (2 * (i % 2 ^ (logW - (k + 1))) + 1) + b =
          2 * S * (i % 2 ^ (logW - (k + 1))) + (S + b) := by ring
      rw [heq]
      split_ifs <;> ring
    have heven_eq :
        (∑ b ∈ Finset.range S,
          if (wf (i / 2 ^ (logW - (k + 1)))).testBit (S * (2 * (i % 2 ^ (logW - (k + 1)))) + b) then
            b else 0) =
        ∑ b ∈ Finset.range S,
          if (wf (i / 2 ^ (logW - (k + 1)))).testBit (2 * S * (i % 2 ^ (logW - (k + 1))) + b) then
            b else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : S * (2 * (i % 2 ^ (logW - (k + 1)))) + b =
          2 * S * (i % 2 ^ (logW - (k + 1))) + b := by ring
      rw [heq]
    rw [heven_eq, show (2 ^ k : ℕ) = S from rfl, add_assoc, ← hodd_split]

theorem word_init_bits (logW L : ℕ) (wf : ℕ → ℕ) (hwf : ∀ i < L, wf i < 2 ^ (2 ^ logW)) :
    word (2 ^ (2 ^ logW)) L wf =
      word (2 ^ 1) (2 ^ logW * L)
        (fun j => ∑ b ∈ Finset.range 1,
          if (wf (j / (2 ^ logW))).testBit (1 * (j % (2 ^ logW)) + b) then 1 else 0) := by
  rw [word_repack 1 (2 ^ logW) L _]
  simp only [one_mul, Finset.range_one, Finset.sum_singleton, add_zero]
  refine word_congr fun i hi => ?_
  apply word_eq_of_testBit (w := 1) (by decide)
  · intro j _; split_ifs <;> decide
  · intro j hj b hb
    have hb0 : b = 0 := by omega
    subst hb0
    have hdiv : (2 ^ logW * i + j) / 2 ^ logW = i := by
      rw [Nat.mul_add_div (Nat.two_pow_pos logW), Nat.div_eq_of_lt hj, add_zero]
    have hmod : (2 ^ logW * i + j) % 2 ^ logW = j := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
    by_cases ht : (wf i).testBit j = true <;> simp [ht]
  · intro t ht
    exact Nat.testBit_lt_two_pow ((hwf i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

theorem mask_rep_repack (W k logW N : ℕ) (hW : W = 2 ^ logW) (hk : k < logW) (pat : ℕ)
    (hpat : pat = word (2 ^ (2 * 2 ^ k)) (2 ^ (logW - (k + 1))) (fun _ => 2 ^ (2 ^ k) - 1)) :
    word (2 ^ W) N (fun _ => pat) =
      word (2 ^ (2 * 2 ^ k)) (2 ^ (logW - (k + 1)) * N) (fun _ => 2 ^ (2 ^ k) - 1) := by
  have hW_eq : W = (2 * 2 ^ k) * 2 ^ (logW - (k + 1)) := by
    rw [hW]
    calc 2 ^ logW = 2 ^ ((k + 1) + (logW - (k + 1))) := by congr 1; omega
      _ = 2 ^ (k + 1) * 2 ^ (logW - (k + 1)) := pow_add 2 _ _
      _ = (2 * 2 ^ k) * 2 ^ (logW - (k + 1)) := by rw [pow_succ, mul_comm (2 ^ k) 2]
  rw [hW_eq]
  conv_lhs => arg 3; ext _; rw [hpat]
  rw [← word_repack (2 * 2 ^ k) (2 ^ (logW - (k + 1))) N (fun _ => 2 ^ (2 ^ k) - 1)]

theorem swar128_step0_mask_pat :
    0x55555555555555555555555555555555 = word (2 ^ (2 * 2 ^ 0)) (2 ^ (7 - (0 + 1))) (fun _ => 2 ^ (2 ^ 0) - 1) := by
  have h := repPow_eq_word 2 1 6 (by decide)
  have hd : (0x55555555555555555555555555555555 : ℕ) = repPow 2 1 6 := by decide
  rw [hd]; simpa using h

theorem swar128_step1_mask_pat :
    0x33333333333333333333333333333333 = word (2 ^ (2 * 2 ^ 1)) (2 ^ (7 - (1 + 1))) (fun _ => 2 ^ (2 ^ 1) - 1) := by
  have h := repPow_eq_word 4 3 5 (by decide)
  have hd : (0x33333333333333333333333333333333 : ℕ) = repPow 4 3 5 := by decide
  rw [hd]; simpa using h

theorem swar128_step2_mask_pat :
    0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f = word (2 ^ (2 * 2 ^ 2)) (2 ^ (7 - (2 + 1))) (fun _ => 2 ^ (2 ^ 2) - 1) := by
  have h := repPow_eq_word 8 15 4 (by decide)
  have hd : (0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f : ℕ) = repPow 8 15 4 := by decide
  rw [hd]; simpa using h

theorem swar128_step3_mask_pat :
    0x00ff00ff00ff00ff00ff00ff00ff00ff = word (2 ^ (2 * 2 ^ 3)) (2 ^ (7 - (3 + 1))) (fun _ => 2 ^ (2 ^ 3) - 1) := by
  have h := repPow_eq_word 16 255 3 (by decide)
  have hd : (0x00ff00ff00ff00ff00ff00ff00ff00ff : ℕ) = repPow 16 255 3 := by decide
  rw [hd]; simpa using h

theorem swar128_step4_mask_pat :
    0x0000ffff0000ffff0000ffff0000ffff = word (2 ^ (2 * 2 ^ 4)) (2 ^ (7 - (4 + 1))) (fun _ => 2 ^ (2 ^ 4) - 1) := by
  have h := repPow_eq_word 32 65535 2 (by decide)
  have hd : (0x0000ffff0000ffff0000ffff0000ffff : ℕ) = repPow 32 65535 2 := by decide
  rw [hd]; simpa using h

theorem swar128_step5_mask_pat :
    0x00000000ffffffff00000000ffffffff = word (2 ^ (2 * 2 ^ 5)) (2 ^ (7 - (5 + 1))) (fun _ => 2 ^ (2 ^ 5) - 1) := by
  have h := repPow_eq_word 64 4294967295 1 (by decide)
  have hd : (0x00000000ffffffff00000000ffffffff : ℕ) = repPow 64 4294967295 1 := by decide
  rw [hd]; simpa using h

theorem swar128_step6_mask_pat :
    0x0000000000000000ffffffffffffffff = word (2 ^ (2 * 2 ^ 6)) (2 ^ (7 - (6 + 1))) (fun _ => 2 ^ (2 ^ 6) - 1) := by
  have h := repPow_eq_word 128 18446744073709551615 0 (by decide)
  have hd : (0x0000000000000000ffffffffffffffff : ℕ) = repPow 128 18446744073709551615 0 := by decide
  rw [hd]; simpa using h

theorem swar128CntMomRow_sound (L N : ℕ) (hLN : L ≤ N) (wf : ℕ → ℕ)
    (hwf : ∀ i < L, wf i < 2 ^ 128)
    (m1 m2 m4 m8 m16 m32 m64 : ℕ)
    (hm1 : m1 = word (2 ^ 128) N (fun _ => 0x55555555555555555555555555555555))
    (hm2 : m2 = word (2 ^ 128) N (fun _ => 0x33333333333333333333333333333333))
    (hm4 : m4 = word (2 ^ 128) N (fun _ => 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f))
    (hm8 : m8 = word (2 ^ 128) N (fun _ => 0x00ff00ff00ff00ff00ff00ff00ff00ff))
    (hm16 : m16 = word (2 ^ 128) N (fun _ => 0x0000ffff0000ffff0000ffff0000ffff))
    (hm32 : m32 = word (2 ^ 128) N (fun _ => 0x00000000ffffffff00000000ffffffff))
    (hm64 : m64 = word (2 ^ 128) N (fun _ => 0x0000000000000000ffffffffffffffff)) :
    let res := swar128CntMomRow m1 m2 m4 m8 m16 m32 m64 (word (2 ^ 128) L wf)
    res.1 = word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then 1 else 0) ∧
    res.2 = word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then b else 0) ∧
    (∀ i < L, lane 128 i res.1 = ∑ b ∈ Finset.range 128, if (wf i).testBit b then 1 else 0) ∧
    (∀ i < L, lane 128 i res.2 = ∑ b ∈ Finset.range 128, if (wf i).testBit b then b else 0) := by
  intro res
  have h0_w : word (2 ^ 128) L wf =
      word (2 ^ 1) (2 * (2 ^ 6 * L))
        (fun j => ∑ b ∈ Finset.range 1,
          if (wf (j / 2 ^ 7)).testBit (1 * (j % 2 ^ 7) + b) then 1 else 0) := by
    have h := word_init_bits 7 L wf (by simpa using hwf)
    rw [show (2 ^ 7 : ℕ) = 2 * 2 ^ 6 by decide, mul_assoc] at h
    exact h
  have hp0_w : (0 : ℕ) =
      word (2 ^ 1) (2 * (2 ^ 6 * L))
        (fun j => ∑ b ∈ Finset.range 1,
          if (wf (j / 2 ^ 7)).testBit (1 * (j % 2 ^ 7) + b) then b else 0) := by
    symm
    exact word_zero _ _ fun _ _ => by simp
  have hstep0 :
      ((word (2 ^ 128) L wf &&& m1) + ((word (2 ^ 128) L wf >>> 1) &&& m1),
        (word (2 ^ 128) L wf >>> 1) &&& m1) =
      swarCntMomStep 0 m1 (word (2 ^ 128) L wf, 0) := by
    rw [swarCntMomStep_zero]
  have hm1' : m1 = word (2 ^ (2 * 2 ^ 0)) (2 ^ (7 - (0 + 1)) * N) (fun _ => 2 ^ (2 ^ 0) - 1) := by
    rw [hm1]; exact mask_rep_repack 128 0 7 N rfl (by decide) _ swar128_step0_mask_pat
  have hm2' : m2 = word (2 ^ (2 * 2 ^ 1)) (2 ^ (7 - (1 + 1)) * N) (fun _ => 2 ^ (2 ^ 1) - 1) := by
    rw [hm2]; exact mask_rep_repack 128 1 7 N rfl (by decide) _ swar128_step1_mask_pat
  have hm4' : m4 = word (2 ^ (2 * 2 ^ 2)) (2 ^ (7 - (2 + 1)) * N) (fun _ => 2 ^ (2 ^ 2) - 1) := by
    rw [hm4]; exact mask_rep_repack 128 2 7 N rfl (by decide) _ swar128_step2_mask_pat
  have hm8' : m8 = word (2 ^ (2 * 2 ^ 3)) (2 ^ (7 - (3 + 1)) * N) (fun _ => 2 ^ (2 ^ 3) - 1) := by
    rw [hm8]; exact mask_rep_repack 128 3 7 N rfl (by decide) _ swar128_step3_mask_pat
  have hm16' : m16 = word (2 ^ (2 * 2 ^ 4)) (2 ^ (7 - (4 + 1)) * N) (fun _ => 2 ^ (2 ^ 4) - 1) := by
    rw [hm16]; exact mask_rep_repack 128 4 7 N rfl (by decide) _ swar128_step4_mask_pat
  have hm32' : m32 = word (2 ^ (2 * 2 ^ 5)) (2 ^ (7 - (5 + 1)) * N) (fun _ => 2 ^ (2 ^ 5) - 1) := by
    rw [hm32]; exact mask_rep_repack 128 5 7 N rfl (by decide) _ swar128_step5_mask_pat
  have hm64' : m64 = word (2 ^ (2 * 2 ^ 6)) (2 ^ (7 - (6 + 1)) * N) (fun _ => 2 ^ (2 ^ 6) - 1) := by
    rw [hm64]; exact mask_rep_repack 128 6 7 N rfl (by decide) _ swar128_step6_mask_pat
  have hst0 := swar_step_invariant 7 L N 0 (by decide) hLN wf (by simpa using hwf) m1 hm1'
  have hst1 := swar_step_invariant 7 L N 1 (by decide) hLN wf (by simpa using hwf) m2 hm2'
  have hst2 := swar_step_invariant 7 L N 2 (by decide) hLN wf (by simpa using hwf) m4 hm4'
  have hst3 := swar_step_invariant 7 L N 3 (by decide) hLN wf (by simpa using hwf) m8 hm8'
  have hst4 := swar_step_invariant 7 L N 4 (by decide) hLN wf (by simpa using hwf) m16 hm16'
  have hst5 := swar_step_invariant 7 L N 5 (by decide) hLN wf (by simpa using hwf) m32 hm32'
  have hst6 := swar_step_invariant 7 L N 6 (by decide) hLN wf (by simpa using hwf) m64 hm64'
  have hres : res =
      (word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then 1 else 0),
       word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then b else 0)) := by
    change swar128CntMomRow m1 m2 m4 m8 m16 m32 m64 (word (2 ^ 128) L wf) = _
    unfold swar128CntMomRow
    dsimp only
    rw [hstep0]
    rw [show (2 ^ 0 : ℕ) = 1 from rfl, show (7 - 0 : ℕ) = 7 by decide,
      show (7 - (0 + 1) : ℕ) = 6 by decide] at hst0
    conv_lhs => arg 3; arg 3; arg 3; arg 3; arg 3; arg 3; arg 3; arg 1; rw [h0_w]
    conv_lhs => arg 3; arg 3; arg 3; arg 3; arg 3; arg 3; arg 3; arg 2; rw [hp0_w]
    rw [hst0]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hst1 ⊢
    rw [show 2 * (32 * L) = 64 * L by ring] at hst1
    rw [hst1]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hst2 ⊢
    rw [show 2 * (16 * L) = 32 * L by ring] at hst2
    rw [hst2]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hst3 ⊢
    rw [show 2 * (8 * L) = 16 * L by ring] at hst3
    rw [hst3]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hst4 ⊢
    rw [show 2 * (4 * L) = 8 * L by ring] at hst4
    rw [hst4]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hst5 ⊢
    rw [show 2 * (2 * L) = 4 * L by ring] at hst5
    rw [hst5]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hst6 ⊢
    rw [show 2 * (1 * L) = 2 * L by ring, show 1 * L = L by ring] at hst6
    rw [hst6]
    simp only [Nat.div_one, Nat.mod_one, mul_zero, zero_add]
  have h1 : res.1 = word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then 1 else 0) :=
    congrArg Prod.fst hres
  have h2 : res.2 = word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then b else 0) :=
    congrArg Prod.snd hres
  refine ⟨h1, h2, ?_, ?_⟩
  · intro i hi
    rw [h1]
    exact lane_word 128 L _ (fun j _ => lt_of_le_of_lt (bit_sum_le_pow 128 _) (by decide)) hi
  · intro i hi
    rw [h2]
    exact lane_word 128 L _ (fun j _ => by
      have hm := mom_sum_le 128 (fun b => (wf j).testBit b)
      omega) hi

theorem repPow_64_to_128 (v64 v128 logL : ℕ)
    (hv64 : v64 < 2 ^ 64)
    (h128 : v128 = v64 + 2 ^ 64 * v64) :
    repPow 64 v64 (logL + 1) = word (2 ^ 128) (2 ^ logL) (fun _ => v128) := by
  rw [repPow_eq_word 64 v64 (logL + 1) hv64,
    show 2 ^ (logL + 1) = 2 * 2 ^ logL by rw [pow_succ, mul_comm],
    word_repack 64 2 (2 ^ logL) _]
  refine word_congr fun i _ => ?_
  rw [h128]
  simp [word, Finset.sum_range_succ, pow_zero, pow_one, mul_comm]

theorem swar128CntMomRowCtx_sound (L logL : ℕ) (hL : L ≤ 2 ^ logL) (wf : ℕ → ℕ)
    (hwf : ∀ i < L, wf i < 2 ^ 128) :
    let res := swar128CntMomRowCtx (mkSwar128Ctx logL) (word (2 ^ 128) L wf)
    res.1 = word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then 1 else 0) ∧
    res.2 = word (2 ^ 128) L (fun i => ∑ b ∈ Finset.range 128, if (wf i).testBit b then b else 0) ∧
    (∀ i < L, lane 128 i res.1 = ∑ b ∈ Finset.range 128, if (wf i).testBit b then 1 else 0) ∧
    (∀ i < L, lane 128 i res.2 = ∑ b ∈ Finset.range 128, if (wf i).testBit b then b else 0) := by
  exact swar128CntMomRow_sound L (2 ^ logL) hL wf hwf
    (mkSwar128Ctx logL).m1 (mkSwar128Ctx logL).m2 (mkSwar128Ctx logL).m4
    (mkSwar128Ctx logL).m8 (mkSwar128Ctx logL).m16 (mkSwar128Ctx logL).m32
    (mkSwar128Ctx logL).m64
    (repPow_64_to_128 0x5555555555555555 0x55555555555555555555555555555555 logL (by decide) (by decide))
    (repPow_64_to_128 0x3333333333333333 0x33333333333333333333333333333333 logL (by decide) (by decide))
    (repPow_64_to_128 0x0f0f0f0f0f0f0f0f 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f logL (by decide) (by decide))
    (repPow_64_to_128 0x00ff00ff00ff00ff 0x00ff00ff00ff00ff00ff00ff00ff00ff logL (by decide) (by decide))
    (repPow_64_to_128 0x0000ffff0000ffff 0x0000ffff0000ffff0000ffff0000ffff logL (by decide) (by decide))
    (repPow_64_to_128 0x00000000ffffffff 0x00000000ffffffff00000000ffffffff logL (by decide) (by decide))
    (repPow_eq_word 128 0x0000000000000000ffffffffffffffff logL (by decide))

theorem odd_coprime_iff (m p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Nat.Coprime (2 * m + 1) p ↔ m % p ≠ (p - 1) / 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hp2
    · exact h1
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hcop : Nat.Coprime (2 * m + 1) p ↔ ¬ (p ∣ 2 * m + 1) := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd
  rw [hcop, not_iff_not, Nat.dvd_iff_mod_eq_zero]
  have hm_split : 2 * m + 1 = 2 * p * (m / p) + (2 * (m % p) + 1) := by
    have := Nat.div_add_mod m p
    linarith
  have hmod_eq : (2 * m + 1) % p = (2 * (m % p) + 1) % p := by
    rw [hm_split, show 2 * p * (m / p) = p * (2 * (m / p)) by ring, Nat.mul_add_mod]
  rw [hmod_eq]
  have hm_lt : m % p < p := Nat.mod_lt m hp_pos
  constructor
  · intro hzero
    have hdvd : p ∣ 2 * (m % p) + 1 := Nat.dvd_of_mod_eq_zero hzero
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by rw [hq0, mul_zero] at hq; omega
    have hq1 : q = 1 := by
      have : p * q < 2 * p := by omega
      have hq_lt2 : q < 2 := by nlinarith
      omega
    rw [hq1, mul_one] at hq
    omega
  · intro hne
    rw [hne, ← hp_eq, Nat.mod_self]

def wheel37 : ℕ := 7420738134810

theorem odd_coprime_wheel_iff (m : ℕ) :
    Nat.Coprime (2 * m + 1) wheel37 ↔
      m % 3 ≠ 1 ∧ m % 5 ≠ 2 ∧ m % 7 ≠ 3 ∧ m % 11 ≠ 5 ∧ m % 13 ≠ 6 ∧
      m % 17 ≠ 8 ∧ m % 19 ≠ 9 ∧ m % 23 ≠ 11 ∧ m % 29 ≠ 14 ∧ m % 31 ≠ 15 ∧ m % 37 ≠ 18 := by
  have hfact : wheel37 = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * (31 * 37)))))))))) := by
    decide
  have h2 : Nat.Coprime (2 * m + 1) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.dvd_iff_mod_eq_zero]
    omega
  rw [hfact]
  simp only [Nat.coprime_mul_iff_right]
  rw [show (2 * m + 1).Coprime 2 ↔ True from iff_true_intro h2, true_and,
    odd_coprime_iff m 3 (by decide) (by decide),
    odd_coprime_iff m 5 (by decide) (by decide),
    odd_coprime_iff m 7 (by decide) (by decide),
    odd_coprime_iff m 11 (by decide) (by decide),
    odd_coprime_iff m 13 (by decide) (by decide),
    odd_coprime_iff m 17 (by decide) (by decide),
    odd_coprime_iff m 19 (by decide) (by decide),
    odd_coprime_iff m 23 (by decide) (by decide),
    odd_coprime_iff m 29 (by decide) (by decide),
    odd_coprime_iff m 31 (by decide) (by decide),
    odd_coprime_iff m 37 (by decide) (by decide)]

def laneMul48Loop (maskA : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, j, A, B, acc =>
      let bit := (A >>> j) &&& maskA
      let msk := (bit <<< 32) - bit
      let term := (B &&& msk) <<< j
      laneMul48Loop maskA rem (j + 1) A B (acc + term)

def laneMul48 (k : ℕ) (maskA maskB A B : ℕ) : ℕ :=
  laneMul48Loop maskA k 0 A (B &&& maskB) 0

def partialMul (a b j rem : ℕ) : ℕ :=
  ∑ t ∈ Finset.range rem, if a.testBit (j + t) then b * 2 ^ (j + t) else 0

theorem sum_range_testBit (k x : ℕ) (hx : x < 2 ^ k) :
    (∑ t ∈ Finset.range k, if x.testBit t then 2 ^ t else 0) = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hx2 : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
    have hrest : (∑ t ∈ Finset.range k, if x.testBit (t + 1) then 2 ^ (t + 1) else 0) =
        2 * (∑ t ∈ Finset.range k, if (x / 2).testBit t then 2 ^ t else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have htb : x.testBit (t + 1) = (x / 2).testBit t := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          pow_succ, mul_comm (2 ^ t) 2, Nat.div_div_eq_div_mul]
      rw [htb, pow_succ]
      split_ifs <;> ring
    rw [hrest, ih (x / 2) hx2]
    have h0 : (if x.testBit 0 then (2 ^ 0 : ℕ) else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod2 with h0' | h1'
      · simp [h0']
      · simp [h1']
    rw [h0]
    omega

theorem extract_bit48 (L N j : ℕ) (hLN : L ≤ N) (hj : j < 48)
    (af : ℕ → ℕ) (haf : ∀ i < L, af i < 2 ^ 48)
    (maskA : ℕ) (hmA : maskA = word (2 ^ 48) N (fun _ => 1)) :
    (word (2 ^ 48) L af >>> j) &&& maskA =
      word (2 ^ 48) L (fun i => if (af i).testBit j then 1 else 0) := by
  rw [hmA]
  apply word_eq_of_testBit (w := 48) (by decide)
  · intro i _; split_ifs <;> decide
  · intro i hi b hb
    have hiN : i < N := lt_of_lt_of_le hi hLN
    rw [Nat.testBit_and, Nat.testBit_shiftRight,
      word_testBit (fun _ => 1) (fun _ _ => by decide) hiN hb]
    by_cases hb0 : b = 0
    · subst hb0
      have h1_0 : (1 : ℕ).testBit 0 = true := by decide
      rw [h1_0, Bool.and_true]
      have hpos : j + (48 * i + 0) = 48 * i + j := by omega
      rw [hpos, word_testBit af haf hi hj]
      cases (af i).testBit j <;> simp
    · have h1_b : (1 : ℕ).testBit b = false :=
        Nat.testBit_lt_two_pow (by calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      rw [h1_b, Bool.and_false]
      split_ifs <;> exact (Nat.testBit_lt_two_pow (by calc _ < 2 ^ 1 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))).symm
  · intro t ht
    rw [Nat.testBit_and, Nat.testBit_shiftRight, high_bit af haf (by omega), Bool.false_and]

theorem laneMul48Loop_word (L N : ℕ) (hLN : L ≤ N)
    (af bf : ℕ → ℕ) (haf : ∀ i < L, af i < 2 ^ 48) (hbf : ∀ i < L, bf i < 2 ^ 32)
    (maskA : ℕ) (hmA : maskA = word (2 ^ 48) N (fun _ => 1)) :
    ∀ (rem j : ℕ), j + rem ≤ 16 →
      ∀ (accf : ℕ → ℕ),
        (∀ i < L, accf i + partialMul (af i) (bf i) j rem < 2 ^ 48) →
        laneMul48Loop maskA rem j (word (2 ^ 48) L af) (word (2 ^ 48) L bf) (word (2 ^ 48) L accf) =
          word (2 ^ 48) L (fun i => accf i + partialMul (af i) (bf i) j rem) := by
  intro rem
  induction rem with
  | zero =>
    intro j _ accf _
    simp [laneMul48Loop, partialMul]
  | succ rem ih =>
    intro j hjr accf hbound
    have hj48 : j < 48 := by omega
    have hbit : (word (2 ^ 48) L af >>> j) &&& maskA =
        word (2 ^ 48) L (fun i => if (af i).testBit j then 1 else 0) :=
      extract_bit48 L N j hLN hj48 af haf maskA hmA
    have hmsk : ((((word (2 ^ 48) L af >>> j) &&& maskA) <<< 32) -
        ((word (2 ^ 48) L af >>> j) &&& maskA)) =
        word (2 ^ 48) L (fun i => if (af i).testBit j then 2 ^ 32 - 1 else 0) := by
      rw [hbit, Nat.shiftLeft_eq, word_mul_right, word_sub]
      · refine word_congr fun i _ => ?_
        split_ifs <;> simp
      · intro i _; split_ifs <;> omega
    have hbf48 : ∀ i < L, bf i < 2 ^ 48 := fun i hi =>
      lt_trans (hbf i hi) (by decide)
    have hmsk48 : ∀ i < L, (if (af i).testBit j then 2 ^ 32 - 1 else 0) < 2 ^ 48 := fun i _ => by
      split_ifs <;> decide
    have hband : (word (2 ^ 48) L bf &&&
        ((((word (2 ^ 48) L af >>> j) &&& maskA) <<< 32) -
          ((word (2 ^ 48) L af >>> j) &&& maskA))) =
        word (2 ^ 48) L (fun i => if (af i).testBit j then bf i else 0) := by
      rw [hmsk, word_and (by decide) bf _ hbf48 hmsk48]
      refine word_congr fun i hi => ?_
      split_ifs
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hbf i hi)]
      · simp
    have hterm : ((word (2 ^ 48) L bf &&&
        ((((word (2 ^ 48) L af >>> j) &&& maskA) <<< 32) -
          ((word (2 ^ 48) L af >>> j) &&& maskA))) <<< j) =
        word (2 ^ 48) L (fun i => if (af i).testBit j then bf i * 2 ^ j else 0) := by
      rw [hband, Nat.shiftLeft_eq, word_mul_right]
      refine word_congr fun i _ => ?_
      split_ifs <;> simp
    have hsplit_pm : ∀ i,
        partialMul (af i) (bf i) j (rem + 1) =
          (if (af i).testBit j then bf i * 2 ^ j else 0) + partialMul (af i) (bf i) (j + 1) rem := by
      intro i
      dsimp [partialMul]
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have heq : j + (t + 1) = j + 1 + t := by omega
      rw [heq]
    let accf' := fun i => accf i + (if (af i).testBit j then bf i * 2 ^ j else 0)
    have hbound' : ∀ i < L, accf' i + partialMul (af i) (bf i) (j + 1) rem < 2 ^ 48 := by
      intro i hi
      have hb := hbound i hi
      rw [hsplit_pm i] at hb
      dsimp [accf']
      omega
    unfold laneMul48Loop
    dsimp only
    rw [hterm, word_add]
    have hrec := ih (j + 1) (by omega) accf' hbound'
    rw [hrec]
    refine word_congr fun i _ => ?_
    dsimp [accf']
    rw [hsplit_pm i]
    ring

theorem laneMul48_sound (k L N : ℕ) (hk : k ≤ 16) (hLN : L ≤ N)
    (af bf : ℕ → ℕ) (haf : ∀ i < L, af i < 2 ^ k) (hbf : ∀ i < L, bf i < 2 ^ 32)
    (maskA maskB : ℕ)
    (hmA : maskA = word (2 ^ 48) N (fun _ => 1))
    (hmB : maskB = word (2 ^ 48) N (fun _ => 2 ^ 32 - 1)) :
    let res := laneMul48 k maskA maskB (word (2 ^ 48) L af) (word (2 ^ 48) L bf)
    (∀ i < L, af i * bf i < 2 ^ 48) ∧
    res = word (2 ^ 48) L (fun i => af i * bf i) ∧
    (∀ i < L, lane 48 i res = af i * bf i) := by
  intro res
  have haf48 : ∀ i < L, af i < 2 ^ 48 := fun i hi =>
    lt_of_lt_of_le (haf i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hmul_lt : ∀ i < L, af i * bf i < 2 ^ 48 := fun i hi => by
    have ha : af i < 2 ^ 16 := lt_of_lt_of_le (haf i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have hb := hbf i hi
    have hpow : (2 ^ 16 : ℕ) * 2 ^ 32 = 2 ^ 48 := by decide
    nlinarith
  have hBmask : word (2 ^ 48) L bf &&& maskB = word (2 ^ 48) L bf := by
    rw [word_pad hLN, hmB, word_and (by decide)
      (fun i => if i < L then bf i else 0) (fun _ => 2 ^ 32 - 1)
      (fun i _ => by split_ifs with hi; exact lt_trans (hbf i hi) (by decide); decide)
      (fun _ _ => by decide)]
    refine word_congr fun i _ => ?_
    split_ifs with hi
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hbf i hi)]
    · simp
  have hpm_eq : ∀ i < L, partialMul (af i) (bf i) 0 k = af i * bf i := by
    intro i hi
    dsimp [partialMul]
    have h1 : (∑ t ∈ Finset.range k, if (af i).testBit (0 + t) then bf i * 2 ^ (0 + t) else 0) =
        bf i * (∑ t ∈ Finset.range k, if (af i).testBit t then 2 ^ t else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [zero_add]
      split_ifs <;> ring
    rw [h1, sum_range_testBit k (af i) (haf i hi), mul_comm]
  have hbound : ∀ i < L, 0 + partialMul (af i) (bf i) 0 k < 2 ^ 48 := fun i hi => by
    rw [zero_add, hpm_eq i hi]; exact hmul_lt i hi
  have hzero : (0 : ℕ) = word (2 ^ 48) L (fun _ => 0) :=
    (word_zero (2 ^ 48) L fun _ _ => rfl).symm
  have hloop := laneMul48Loop_word L N hLN af bf haf48 hbf maskA hmA k 0 (by omega : 0 + k ≤ 16) (fun _ => 0) hbound
  have hres_eq : res = word (2 ^ 48) L (fun i => af i * bf i) := by
    change laneMul48 k maskA maskB (word (2 ^ 48) L af) (word (2 ^ 48) L bf) = _
    unfold laneMul48
    rw [hBmask]
    conv_lhs => arg 6; rw [hzero]
    rw [hloop]
    refine word_congr fun i hi => ?_
    rw [zero_add, hpm_eq i hi]
  refine ⟨hmul_lt, hres_eq, ?_⟩
  intro i hi
  rw [hres_eq]
  exact lane_word 48 L (fun j => af j * bf j) hmul_lt hi

end T784G4.Stage1.SwarSound
