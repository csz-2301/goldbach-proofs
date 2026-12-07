import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M04S1Anchors
import Conjectures.Cuts.Task784adf3ee775545957178eba.M07S2HatCoarsenP01

namespace T784G4.Stage2.HatCoarsen
section
open Finset HatBase
def dsumChunk240 (m240 d240 X : ℕ) : ℕ :=
  dsumChunk4 60 m240 d240 X

def mulCert60 (bits maskM m240 d240 X dX Y dY : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  mulCert4 60 bits maskM m240 d240 X dX Y dY

def sqrCert60 (bits maskM m240 d240 X dX : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  sqrCert4 60 bits maskM m240 d240 X dX

theorem mulCert60_sound (L240 : ℕ) (hL240 : L240 * L240 * 2 ^ 60 < 2 ^ 240 - 1)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ k < 4 * L240, fa k < 2 ^ 60)
    (hfb : ∀ k < 4 * L240, fb k < 2 ^ 60)
    (A B dA dB : ℕ)
    (hA : A = word (2 ^ 60) (4 * L240) fa)
    (hB : B = word (2 ^ 60) (4 * L240) fb)
    (hdA : dA = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) A)
    (hdB : dB = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) B)
    (hok : (mulCert60 (240 * L240) ((1 <<< (240 * L240)) - 1)
        (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) A dA B dB).1 = true) :
    let res := mulCert60 (240 * L240) ((1 <<< (240 * L240)) - 1)
        (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) A dA B dB
    (∀ j < 8 * L240, conv fa fb (4 * L240) (4 * L240) j < 2 ^ 60) ∧
    (∀ j < 8 * L240, lane 60 j (A * B) = conv fa fb (4 * L240) (4 * L240) j) ∧
    res.2.1 = word (2 ^ 60) (4 * L240) (conv fa fb (4 * L240) (4 * L240)) ∧
    res.2.2.1 = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) res.2.1 ∧
    res.2.2.2.1 = word (2 ^ 60) (4 * L240) (fun j => conv fa fb (4 * L240) (4 * L240) (4 * L240 + j)) ∧
    res.2.2.2.2 = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) res.2.2.2.1 ∧
    (∀ j < 4 * L240, lane 60 j res.2.1 = conv fa fb (4 * L240) (4 * L240) j) ∧
    (∀ j < 4 * L240, lane 60 j res.2.2.2.1 = conv fa fb (4 * L240) (4 * L240) (4 * L240 + j)) :=
  mulCert4_sound 60 L240 (by norm_num) hL240 fa fb hfa hfb A B dA dB hA hB hdA hdB hok

theorem sqrCert60_sound (L240 : ℕ) (hL240 : L240 * L240 * 2 ^ 60 < 2 ^ 240 - 1)
    (fa : ℕ → ℕ)
    (hfa : ∀ k < 4 * L240, fa k < 2 ^ 60)
    (A dA : ℕ)
    (hA : A = word (2 ^ 60) (4 * L240) fa)
    (hdA : dA = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) A)
    (hok : (sqrCert60 (240 * L240) ((1 <<< (240 * L240)) - 1)
        (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) A dA).1 = true) :
    let res := sqrCert60 (240 * L240) ((1 <<< (240 * L240)) - 1)
        (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) A dA
    (∀ j < 8 * L240, conv fa fa (4 * L240) (4 * L240) j < 2 ^ 60) ∧
    (∀ j < 8 * L240, lane 60 j (Nat.pow A 2) = conv fa fa (4 * L240) (4 * L240) j) ∧
    res.2.1 = word (2 ^ 60) (4 * L240) (conv fa fa (4 * L240) (4 * L240)) ∧
    res.2.2.1 = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) res.2.1 ∧
    res.2.2.2.1 = word (2 ^ 60) (4 * L240) (fun j => conv fa fa (4 * L240) (4 * L240) (4 * L240 + j)) ∧
    res.2.2.2.2 = dsumChunk240 (rep 240 L240 ((1 <<< 60) - 1)) ((1 <<< 240) - 1) res.2.2.2.1 ∧
    (∀ j < 4 * L240, lane 60 j res.2.1 = conv fa fa (4 * L240) (4 * L240) j) ∧
    (∀ j < 4 * L240, lane 60 j res.2.2.2.1 = conv fa fa (4 * L240) (4 * L240) (4 * L240 + j)) :=
  sqrCert4_sound 60 L240 (by norm_num) hL240 fa hfa A dA hA hdA hok

def masks12to48 (d : ℕ) : List ℕ := mkMasks 48 12 d 0
def expand12to48 (d : ℕ) (ms : List ℕ) (x : ℕ) : ℕ := expandM 48 12 d ms x
def masks12to60 (d : ℕ) : List ℕ := mkMasks 60 12 d 0
def expand12to60 (d : ℕ) (ms : List ℕ) (x : ℕ) : ℕ := expandM 60 12 d ms x
def masks48to60 (d : ℕ) : List ℕ := mkMasks 60 48 d 0
def expand48to60 (d : ℕ) (ms : List ℕ) (x : ℕ) : ℕ := expandM 60 48 d ms x
theorem expand12to48_sound (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ d, f i < 2 ^ 12) :
    expand12to48 d (masks12to48 d) (word (2 ^ 12) (2 ^ d) f) = word (2 ^ 48) (2 ^ d) f :=
  expandM_word 48 12 d (by norm_num) (by norm_num) f hf

theorem expand12to60_sound (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ d, f i < 2 ^ 12) :
    expand12to60 d (masks12to60 d) (word (2 ^ 12) (2 ^ d) f) = word (2 ^ 60) (2 ^ d) f :=
  expandM_word 60 12 d (by norm_num) (by norm_num) f hf

theorem expand48to60_sound (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 2 ^ d, f i < 2 ^ 48) :
    expand48to60 d (masks48to60 d) (word (2 ^ 48) (2 ^ d) f) = word (2 ^ 60) (2 ^ d) f :=
  expandM_word 60 48 d (by norm_num) (by norm_num) f hf

def hat2Fn (f : ℕ → ℕ) (c : ℕ) : ℕ :=
  (if c = 0 then 0 else f (2 * c - 1)) + 2 * f (2 * c) + f (2 * c + 1)

def hat4Fn (f : ℕ → ℕ) (c : ℕ) : ℕ :=
  hat2Fn (hat2Fn f) c

def mkHatMasks (w d : ℕ) : List ℕ :=
  mkMasks (Nat.add w w) w d 0

def mkHatEvenMask (w L : ℕ) : ℕ :=
  rep (Nat.add w w) L (Nat.sub (Nat.shiftLeft 1 w) 1)

def hat2Word (w d maskEven : ℕ) (ms : List ℕ) (prevLast X : ℕ) : ℕ :=
  let prev := Nat.land (Nat.add (Nat.shiftLeft X w) prevLast) maskEven
  let even := Nat.land X maskEven
  let odd := Nat.land (Nat.shiftRight X w) maskEven
  let sum2w := Nat.add (Nat.add prev (Nat.shiftLeft even 1)) odd
  compactM (Nat.add w w) w d ms sum2w

def hat4Word (w d maskEven1 : ℕ) (ms1 : List ℕ) (maskEven2 : ℕ) (ms2 : List ℕ)
    (prevLast1 prevLast2 X : ℕ) : ℕ :=
  let y := hat2Word w (Nat.add d 1) maskEven1 ms1 prevLast1 X
  hat2Word w d maskEven2 ms2 prevLast2 y

theorem land_add_pow2_mul_of_lt {A B m K : ℕ} (hA : A < 2 ^ K) (hm : m < 2 ^ K) :
    (A + 2 ^ K * B) &&& m = A &&& m := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < K
  · have hmod : (A + 2 ^ K * B) % 2 ^ K = A := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
    have hbit := congrArg (fun z : ℕ => z.testBit p) hmod
    rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and] at hbit
    rw [Nat.testBit_and, Nat.testBit_and, hbit]
  · have hbig : 2 ^ K ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm0 : m.testBit p = false := Nat.testBit_lt_two_pow (hm.trans_le hbig)
    rw [Nat.testBit_and, Nat.testBit_and, hm0, Bool.and_false, Bool.and_false]

theorem hat2Word_word_sound (w d L : ℕ) (hw : 0 < w) (hL : L ≤ 2 ^ d)
    (g : ℕ → ℕ) (prevLast X : ℕ)
    (hprev : prevLast < 2 ^ w)
    (hg : ∀ i < 2 * L, g i < 2 ^ w)
    (hhat : ∀ c < L, (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1) < 2 ^ w)
    (hX : X = word (2 ^ w) (2 * L) g) :
    let res := hat2Word w d (rep (2 * w) L ((1 <<< w) - 1)) (mkMasks (2 * w) w d 0) prevLast X
    res = word (2 ^ w) L (fun c =>
      (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)) ∧
    (∀ c < L, lane w c res =
      (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)) := by
  let outFn (c : ℕ) : ℕ :=
    (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)
  have hw2 : 0 < 2 * w := by omega
  have hwle2 : w ≤ 2 * w := by omega
  have hmask_lt : (1 <<< w) - 1 < 2 ^ (2 * w) := by
    rw [Nat.one_shiftLeft]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) hwle2
    omega
  have hm_lt : rep (2 * w) L ((1 <<< w) - 1) < 2 ^ (2 * w * L) := by
    rw [rep_eq (2 * w) L _ hw2]
    exact word_lt (2 * w) L _ (fun _ _ => hmask_lt)
  have hprev_eq : Nat.land (Nat.add (Nat.shiftLeft X w) prevLast) (rep (2 * w) L ((1 <<< w) - 1)) =
      word (2 ^ (2 * w)) L (fun c => if c = 0 then prevLast else g (2 * c - 1)) := by
    let g' (i : ℕ) : ℕ := if i = 0 then prevLast else g (i - 1)
    have hg' : ∀ i < 2 * L + 1, g' i < 2 ^ w := by
      intro i hi
      dsimp [g']
      split_ifs with h0
      · exact hprev
      · exact hg (i - 1) (by omega)
    have hshift_eq : Nat.add (Nat.shiftLeft X w) prevLast = word (2 ^ w) (2 * L) g' + 2 ^ (2 * w * L) * g' (2 * L) := by
      change (X <<< w) + prevLast = _
      rw [hX, Nat.shiftLeft_eq, mul_comm (word (2 ^ w) (2 * L) g) (2 ^ w), add_comm]
      have hpad1 : prevLast + 2 ^ w * word (2 ^ w) (2 * L) g = word (2 ^ w) (1 + 2 * L) g' := by
        rw [word_split]
        simp only [word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
          ↓reduceIte, g']
        refine congrArg (fun x => prevLast + 2 ^ w * x) ?_
        apply word_congr
        intro j _
        rw [ite_eq_right (by omega), show 1 + j - 1 = j by omega]
      rw [hpad1, show 1 + 2 * L = 2 * L + 1 by omega, word_split]
      simp only [word, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, mul_one,
        Nat.add_zero, ← pow_mul, show w * (2 * L) = 2 * w * L by ring]
    change (Nat.add (Nat.shiftLeft X w) prevLast) &&& (rep (2 * w) L ((1 <<< w) - 1)) = _
    rw [hshift_eq, land_add_pow2_mul_of_lt
      (by rw [← show w * (2 * L) = 2 * w * L by ring]; exact word_lt w (2 * L) g' (fun i hi => hg' i (by omega)))
      hm_lt]
    have hreg := regroup w 2 L (fun r c => g' (2 * c + r))
    have hreg_lhs : word (2 ^ w) (2 * L) (fun i => g' (2 * (i / 2) + i % 2)) = word (2 ^ w) (2 * L) g' := by
      apply word_congr
      intro i _
      have : 2 * (i / 2) + i % 2 = i := by omega
      rw [this]
    have hreg_rhs : word (2 ^ (w * 2)) L (fun c => word (2 ^ w) 2 (fun r => g' (2 * c + r))) =
        word (2 ^ (2 * w)) L (fun c => g' (2 * c) + 2 ^ w * g' (2 * c + 1)) := by
      rw [show w * 2 = 2 * w by ring]
      apply word_congr
      intro c _
      simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one, add_zero, mul_comm (g' (2 * c + 1)) (2 ^ w)]
    rw [← hreg_lhs, hreg, hreg_rhs, Nat.one_shiftLeft]
    have hwand := word_and_rep_mask (2 * w) w w L (le_refl _) hwle2 hw2
      (fun c => g' (2 * c)) (fun c => g' (2 * c + 1))
      (fun c hc => hg' (2 * c) (by omega))
      (fun c hc => by
        have h1 : g' (2 * c + 1) < 2 ^ w := hg' (2 * c + 1) (by omega)
        have h2 : 2 ^ w * g' (2 * c + 1) < 2 ^ w * 2 ^ w := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos w)
        rwa [← pow_add, show w + w = 2 * w by ring] at h2)
    rw [hwand]
    apply word_congr
    intro c _
    dsimp only [g']
    split_ifs with hc0 hc0'
    · rfl
    · omega
    · omega
    · rfl
  have heven_eq : Nat.land X (rep (2 * w) L ((1 <<< w) - 1)) =
      word (2 ^ (2 * w)) L (fun c => g (2 * c)) := by
    have hreg := regroup w 2 L (fun r c => g (2 * c + r))
    have hreg_lhs : word (2 ^ w) (2 * L) (fun i => g (2 * (i / 2) + i % 2)) = word (2 ^ w) (2 * L) g := by
      apply word_congr
      intro i _
      have : 2 * (i / 2) + i % 2 = i := by omega
      rw [this]
    have hreg_rhs : word (2 ^ (w * 2)) L (fun c => word (2 ^ w) 2 (fun r => g (2 * c + r))) =
        word (2 ^ (2 * w)) L (fun c => g (2 * c) + 2 ^ w * g (2 * c + 1)) := by
      rw [show w * 2 = 2 * w by ring]
      apply word_congr
      intro c _
      simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one, add_zero, mul_comm (g (2 * c + 1)) (2 ^ w)]
    change X &&& (rep (2 * w) L ((1 <<< w) - 1)) = _
    rw [hX, ← hreg_lhs, hreg, hreg_rhs, Nat.one_shiftLeft]
    exact word_and_rep_mask (2 * w) w w L (le_refl _) hwle2 hw2
      (fun c => g (2 * c)) (fun c => g (2 * c + 1))
      (fun c hc => hg (2 * c) (by omega))
      (fun c hc => by
        have h1 : g (2 * c + 1) < 2 ^ w := hg (2 * c + 1) (by omega)
        have h2 : 2 ^ w * g (2 * c + 1) < 2 ^ w * 2 ^ w := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos w)
        rwa [← pow_add, show w + w = 2 * w by ring] at h2)
  have hodd_eq : Nat.land (Nat.shiftRight X w) (rep (2 * w) L ((1 <<< w) - 1)) =
      word (2 ^ (2 * w)) L (fun c => g (2 * c + 1)) := by
    cases L with
    | zero =>
      simp [rep, word, Nat.land]
    | succ L' =>
      let L1 := L' + 1
      let g_sh (j : ℕ) : ℕ := if j < 2 * L1 - 1 then g (j + 1) else 0
      have hg_sh : ∀ j < 2 * L1, g_sh j < 2 ^ w := by
        intro j _
        dsimp [g_sh]
        split_ifs with hj
        · exact hg (j + 1) (by omega)
        · exact Nat.two_pow_pos w
      have hshr_eq : Nat.shiftRight X w = word (2 ^ w) (2 * L1) g_sh := by
        have hshr1 := word_shr w (2 * L1) 1 g hg (by omega)
        simp only [mul_one] at hshr1
        change X >>> w = _
        rw [hX, hshr1, word_pad (2 ^ w) (2 * L1 - 1) (2 * L1) (fun j => g (1 + j)) (by omega)]
        apply word_congr
        intro j _
        dsimp [g_sh]
        split_ifs <;> simp [Nat.add_comm]
      have hreg := regroup w 2 L1 (fun r c => g_sh (2 * c + r))
      have hreg_lhs : word (2 ^ w) (2 * L1) (fun i => g_sh (2 * (i / 2) + i % 2)) = word (2 ^ w) (2 * L1) g_sh := by
        apply word_congr
        intro i _
        have : 2 * (i / 2) + i % 2 = i := by omega
        rw [this]
      have hreg_rhs : word (2 ^ (w * 2)) L1 (fun c => word (2 ^ w) 2 (fun r => g_sh (2 * c + r))) =
          word (2 ^ (2 * w)) L1 (fun c => g_sh (2 * c) + 2 ^ w * g_sh (2 * c + 1)) := by
        rw [show w * 2 = 2 * w by ring]
        apply word_congr
        intro c _
        simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
          pow_one, add_zero, mul_comm (g_sh (2 * c + 1)) (2 ^ w)]
      change (Nat.shiftRight X w) &&& (rep (2 * w) L1 ((1 <<< w) - 1)) = _
      rw [hshr_eq, ← hreg_lhs, hreg, hreg_rhs, Nat.one_shiftLeft]
      have hwand := word_and_rep_mask (2 * w) w w L1 (le_refl _) hwle2 hw2
        (fun c => g_sh (2 * c)) (fun c => g_sh (2 * c + 1))
        (fun c hc => hg_sh (2 * c) (by omega))
        (fun c hc => by
          have h1 : g_sh (2 * c + 1) < 2 ^ w := hg_sh (2 * c + 1) (by omega)
          have h2 : 2 ^ w * g_sh (2 * c + 1) < 2 ^ w * 2 ^ w := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos w)
          rwa [← pow_add, show w + w = 2 * w by ring] at h2)
      rw [hwand]
      apply word_congr
      intro c hc
      dsimp only [g_sh]
      rw [ite_eq_left (by omega)]
  have heven_sh : Nat.shiftLeft (Nat.land X (rep (2 * w) L ((1 <<< w) - 1))) 1 =
      word (2 ^ (2 * w)) L (fun c => 2 * g (2 * c)) := by
    change (Nat.land X (rep (2 * w) L ((1 <<< w) - 1))) <<< 1 = _
    rw [heven_eq, Nat.shiftLeft_eq, pow_one, word_mul_right]
    apply word_congr
    intro c _
    ring
  have hsum2w :
      Nat.add (Nat.add (Nat.land (Nat.add (Nat.shiftLeft X w) prevLast) (rep (2 * w) L ((1 <<< w) - 1)))
        (Nat.shiftLeft (Nat.land X (rep (2 * w) L ((1 <<< w) - 1))) 1))
        (Nat.land (Nat.shiftRight X w) (rep (2 * w) L ((1 <<< w) - 1))) =
      word (2 ^ (2 * w)) L outFn := by
    rw [hprev_eq, heven_sh, hodd_eq]
    have h1 := word_add (2 ^ (2 * w)) L
      (fun c => if c = 0 then prevLast else g (2 * c - 1)) (fun c => 2 * g (2 * c))
    have h2 := word_add (2 ^ (2 * w)) L
      (fun c => (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c)) (fun c => g (2 * c + 1))
    change (word (2 ^ (2 * w)) L _ + word (2 ^ (2 * w)) L _) + word (2 ^ (2 * w)) L _ = _
    rw [h1, h2]
  have hres :
      hat2Word w d (rep (2 * w) L ((1 <<< w) - 1)) (mkMasks (2 * w) w d 0) prevLast X =
        word (2 ^ w) L outFn := by
    unfold hat2Word
    dsimp only
    rw [hsum2w, show Nat.add w w = 2 * w by change w + w = 2 * w; omega]
    exact compactM_word_pad (2 * w) w d L hw hwle2 hL outFn hhat
  refine ⟨hres, fun c hc => ?_⟩
  rw [hres]
  exact lane_word w L outFn hhat hc

theorem hat2Word_chunk_sound (w d L off : ℕ) (hw : 0 < w) (hL : L ≤ 2 ^ d)
    (f : ℕ → ℕ) (prevLast X : ℕ)
    (hprev : prevLast = if off = 0 then 0 else f (2 * off - 1))
    (hprev_lt : prevLast < 2 ^ w)
    (hf : ∀ i < 2 * L, f (2 * off + i) < 2 ^ w)
    (hhat : ∀ c < L, hat2Fn f (off + c) < 2 ^ w)
    (hX : X = word (2 ^ w) (2 * L) (fun i => f (2 * off + i))) :
    let res := hat2Word w d (rep (2 * w) L ((1 <<< w) - 1)) (mkMasks (2 * w) w d 0) prevLast X
    res = word (2 ^ w) L (fun c => hat2Fn f (off + c)) ∧
    (∀ c < L, lane w c res = hat2Fn f (off + c)) := by
  let g (i : ℕ) : ℕ := f (2 * off + i)
  have hbridge (c : ℕ) :
      (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1) =
        hat2Fn f (off + c) := by
    dsimp only [g, hat2Fn]
    rw [hprev]
    cases c with
    | zero =>
      simp only [↓reduceIte, mul_zero, add_zero]
    | succ c' =>
      have hc0 : c' + 1 ≠ 0 := Nat.succ_ne_zero c'
      have hoc0 : off + (c' + 1) ≠ 0 := by omega
      rw [ite_eq_right hc0, ite_eq_right hoc0]
      have h1 : 2 * off + (2 * (c' + 1) - 1) = 2 * (off + (c' + 1)) - 1 := by omega
      have h2 : 2 * off + 2 * (c' + 1) = 2 * (off + (c' + 1)) := by omega
      have h3 : 2 * off + (2 * (c' + 1) + 1) = 2 * (off + (c' + 1)) + 1 := by omega
      rw [h1, h2, h3]
  have hhat_g : ∀ c < L, (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1) < 2 ^ w := by
    intro c hc
    rw [hbridge c]
    exact hhat c hc
  have hmain := hat2Word_word_sound w d L hw hL g prevLast X hprev_lt hf hhat_g hX
  dsimp only at hmain ⊢
  refine ⟨?_, fun c hc => ?_⟩
  · rw [hmain.1]
    exact word_congr (2 ^ w) L (fun c _ => hbridge c)
  · rw [hmain.2 c hc, hbridge c]

theorem hat4Word_chunk_sound (w d L off : ℕ) (hw : 0 < w) (hL : L ≤ 2 ^ d)
    (f : ℕ → ℕ) (prevLast1 prevLast2 X : ℕ)
    (hprev1 : prevLast1 = if off = 0 then 0 else f (4 * off - 1))
    (hprev2 : prevLast2 = if off = 0 then 0 else hat2Fn f (2 * off - 1))
    (hprev1_lt : prevLast1 < 2 ^ w)
    (hprev2_lt : prevLast2 < 2 ^ w)
    (hf : ∀ i < 4 * L, f (4 * off + i) < 2 ^ w)
    (hhat2 : ∀ j < 2 * L, hat2Fn f (2 * off + j) < 2 ^ w)
    (hhat4 : ∀ c < L, hat4Fn f (off + c) < 2 ^ w)
    (hX : X = word (2 ^ w) (4 * L) (fun i => f (4 * off + i))) :
    let res := hat4Word w d (rep (2 * w) (2 * L) ((1 <<< w) - 1)) (mkMasks (2 * w) w (d + 1) 0)
        (rep (2 * w) L ((1 <<< w) - 1)) (mkMasks (2 * w) w d 0) prevLast1 prevLast2 X
    res = word (2 ^ w) L (fun c => hat4Fn f (off + c)) ∧
    (∀ c < L, lane w c res = hat4Fn f (off + c)) := by
  have hL2 : 2 * L ≤ 2 ^ (d + 1) := by
    rw [pow_succ']
    omega
  have hprev1' : prevLast1 = if 2 * off = 0 then 0 else f (2 * (2 * off) - 1) := by
    rw [hprev1]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · rw [show 2 * (2 * off) - 1 = 4 * off - 1 by omega]
  have hf' : ∀ i < 2 * (2 * L), f (2 * (2 * off) + i) < 2 ^ w := by
    intro i hi
    rw [show 2 * (2 * off) + i = 4 * off + i by ring]
    exact hf i (by omega)
  have hX' : X = word (2 ^ w) (2 * (2 * L)) (fun i => f (2 * (2 * off) + i)) := by
    rw [hX, show 2 * (2 * L) = 4 * L by ring]
    apply word_congr
    intro i _
    rw [show 2 * (2 * off) + i = 4 * off + i by ring]
  have hy := hat2Word_chunk_sound w (d + 1) (2 * L) (2 * off) hw hL2 f prevLast1 X
    hprev1' hprev1_lt hf' hhat2 hX'
  have hz := hat2Word_chunk_sound w d L off hw hL (hat2Fn f) prevLast2
    (hat2Word w (d + 1) (rep (2 * w) (2 * L) ((1 <<< w) - 1)) (mkMasks (2 * w) w (d + 1) 0) prevLast1 X)
    hprev2 hprev2_lt hhat2 hhat4 hy.1
  unfold hat4Word
  exact hz

noncomputable def hat2R (f : ℕ → ℝ) (c : ℕ) : ℝ :=
  (if c = 0 then 0 else f (2 * c - 1)) + 2 * f (2 * c) + f (2 * c + 1)

noncomputable def hat4R (f : ℕ → ℝ) (c : ℕ) : ℝ :=
  hat2R (hat2R f) c

theorem hat2Fn_cast (f : ℕ → ℕ) (c : ℕ) :
    (hat2Fn f c : ℝ) = hat2R (fun i => (f i : ℝ)) c := by
  unfold hat2Fn hat2R
  split_ifs <;> push_cast <;> ring

theorem hat4Fn_cast (f : ℕ → ℕ) (c : ℕ) :
    (hat4Fn f c : ℝ) = hat4R (fun i => (f i : ℝ)) c := by
  unfold hat4Fn hat4R
  have h1 : (fun i => (hat2Fn f i : ℝ)) = hat2R (fun i => (f i : ℝ)) :=
    funext (hat2Fn_cast f)
  rw [hat2Fn_cast, h1]

noncomputable def split2pt (j : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  (if i = j then 1 - θ else 0) + (if i = j + 1 then θ else 0)

noncomputable def hat2Theta (j : ℕ) (θ : ℝ) : ℝ :=
  (((j % 2 : ℕ) : ℝ) + θ) / 2

noncomputable def hat4Theta (j : ℕ) (θ : ℝ) : ℝ :=
  (((j % 4 : ℕ) : ℝ) + θ) / 4

theorem hat4Theta_eq (j : ℕ) (θ : ℝ) :
    hat2Theta (j / 2) (hat2Theta j θ) = hat4Theta j θ := by
  unfold hat2Theta hat4Theta
  have hdiv : j % 4 = 2 * ((j / 2) % 2) + j % 2 := by omega
  rw [hdiv]
  push_cast
  ring

theorem hat2R_split2pt (j : ℕ) (θ : ℝ) (c : ℕ) :
    hat2R (split2pt j θ) c = 2 * split2pt (j / 2) (hat2Theta j θ) c := by
  unfold hat2R split2pt hat2Theta
  have hm : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hm with h0 | h1
  · rw [h0]
    have hj : j = 2 * (j / 2) := by omega
    conv_lhs => rw [hj]
    by_cases hc0 : c = 0
    · subst hc0
      by_cases hj0 : j / 2 = 0
      · simp [hj0]; ring
      · rw [ite_eq_left rfl,
          ite_eq_right (by omega : (0 : ℕ) ≠ 2 * (j / 2)),
          ite_eq_right (by omega : (0 : ℕ) ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : (1 : ℕ) ≠ 2 * (j / 2)),
          ite_eq_right (by omega : (1 : ℕ) ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : (0 : ℕ) ≠ j / 2),
          ite_eq_right (by omega : (0 : ℕ) ≠ j / 2 + 1)]
        ring
    · rw [ite_eq_right hc0]
      by_cases hca : c = j / 2
      · subst hca
        rw [ite_eq_right (by omega : 2 * (j / 2) - 1 ≠ 2 * (j / 2)),
          ite_eq_right (by omega : 2 * (j / 2) - 1 ≠ 2 * (j / 2) + 1),
          ite_eq_left rfl,
          ite_eq_right (by omega : 2 * (j / 2) ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : 2 * (j / 2) + 1 ≠ 2 * (j / 2)),
          ite_eq_left rfl,
          ite_eq_right (by omega : j / 2 ≠ j / 2 + 1)]
        simp only [↓reduceIte]
        ring
      · by_cases hcb : c = j / 2 + 1
        · subst hcb
          rw [ite_eq_right (by omega : 2 * (j / 2 + 1) - 1 ≠ 2 * (j / 2)),
            ite_eq_left (by omega : 2 * (j / 2 + 1) - 1 = 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * (j / 2 + 1) ≠ 2 * (j / 2)),
            ite_eq_right (by omega : 2 * (j / 2 + 1) ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * (j / 2 + 1) + 1 ≠ 2 * (j / 2)),
            ite_eq_right (by omega : 2 * (j / 2 + 1) + 1 ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : j / 2 + 1 ≠ j / 2),
            ite_eq_left rfl]
          ring
        · rw [ite_eq_right (by omega : 2 * c - 1 ≠ 2 * (j / 2)),
            ite_eq_right (by omega : 2 * c - 1 ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * c ≠ 2 * (j / 2)),
            ite_eq_right (by omega : 2 * c ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * c + 1 ≠ 2 * (j / 2)),
            ite_eq_right (by omega : 2 * c + 1 ≠ 2 * (j / 2) + 1),
            ite_eq_right hca, ite_eq_right hcb]
          ring
  · rw [h1]
    have hj : j = 2 * (j / 2) + 1 := by omega
    conv_lhs => rw [hj]
    by_cases hc0 : c = 0
    · subst hc0
      by_cases hj0 : j / 2 = 0
      · simp [hj0]; ring
      · rw [ite_eq_left rfl,
          ite_eq_right (by omega : (0 : ℕ) ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : (0 : ℕ) ≠ 2 * (j / 2) + 1 + 1),
          ite_eq_right (by omega : (1 : ℕ) ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : (1 : ℕ) ≠ 2 * (j / 2) + 1 + 1),
          ite_eq_right (by omega : (0 : ℕ) ≠ j / 2),
          ite_eq_right (by omega : (0 : ℕ) ≠ j / 2 + 1)]
        ring
    · rw [ite_eq_right hc0]
      by_cases hca : c = j / 2
      · subst hca
        rw [ite_eq_right (by omega : 2 * (j / 2) - 1 ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : 2 * (j / 2) - 1 ≠ 2 * (j / 2) + 1 + 1),
          ite_eq_right (by omega : 2 * (j / 2) ≠ 2 * (j / 2) + 1),
          ite_eq_right (by omega : 2 * (j / 2) ≠ 2 * (j / 2) + 1 + 1),
          ite_eq_left rfl,
          ite_eq_right (by omega : 2 * (j / 2) + 1 ≠ 2 * (j / 2) + 1 + 1),
          ite_eq_right (by omega : j / 2 ≠ j / 2 + 1)]
        simp only [↓reduceIte]
        ring
      · by_cases hcb : c = j / 2 + 1
        · subst hcb
          rw [ite_eq_left (by omega : 2 * (j / 2 + 1) - 1 = 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * (j / 2 + 1) - 1 ≠ 2 * (j / 2) + 1 + 1),
            ite_eq_right (by omega : 2 * (j / 2 + 1) ≠ 2 * (j / 2) + 1),
            ite_eq_left (by omega : 2 * (j / 2 + 1) = 2 * (j / 2) + 1 + 1),
            ite_eq_right (by omega : 2 * (j / 2 + 1) + 1 ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * (j / 2 + 1) + 1 ≠ 2 * (j / 2) + 1 + 1),
            ite_eq_right (by omega : j / 2 + 1 ≠ j / 2),
            ite_eq_left rfl]
          ring
        · rw [ite_eq_right (by omega : 2 * c - 1 ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * c - 1 ≠ 2 * (j / 2) + 1 + 1),
            ite_eq_right (by omega : 2 * c ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * c ≠ 2 * (j / 2) + 1 + 1),
            ite_eq_right (by omega : 2 * c + 1 ≠ 2 * (j / 2) + 1),
            ite_eq_right (by omega : 2 * c + 1 ≠ 2 * (j / 2) + 1 + 1),
            ite_eq_right hca, ite_eq_right hcb]
          ring

theorem hat2R_smul (a : ℝ) (f : ℕ → ℝ) (c : ℕ) :
    hat2R (fun i => a * f i) c = a * hat2R f c := by
  unfold hat2R
  split_ifs <;> ring

theorem hat4R_smul (a : ℝ) (f : ℕ → ℝ) (c : ℕ) :
    hat4R (fun i => a * f i) c = a * hat4R f c := by
  unfold hat4R
  have h : hat2R (fun i => a * f i) = fun i => a * hat2R f i :=
    funext (hat2R_smul a f)
  rw [h, hat2R_smul]

theorem hat2R_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ℕ) :
    hat2R (fun i => ∑ a ∈ s, f a i) c = ∑ a ∈ s, hat2R (f a) c := by
  unfold hat2R
  split_ifs
  · simp [Finset.mul_sum, Finset.sum_add_distrib]
  · simp [Finset.mul_sum, Finset.sum_add_distrib]

theorem hat4R_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ℕ) :
    hat4R (fun i => ∑ a ∈ s, f a i) c = ∑ a ∈ s, hat4R (f a) c := by
  unfold hat4R
  have h : hat2R (fun i => ∑ a ∈ s, f a i) = fun i => ∑ a ∈ s, hat2R (f a) i :=
    funext (hat2R_sum s f)
  rw [h, hat2R_sum]

theorem hat4R_split2pt (j : ℕ) (θ : ℝ) (c : ℕ) :
    hat4R (split2pt j θ) c = 4 * split2pt (j / 4) (hat4Theta j θ) c := by
  unfold hat4R
  have h1 : hat2R (split2pt j θ) = fun k => 2 * split2pt (j / 2) (hat2Theta j θ) k :=
    funext (hat2R_split2pt j θ)
  rw [h1, hat2R_smul, hat2R_split2pt, hat4Theta_eq, show j / 2 / 2 = j / 4 by omega]
  ring

theorem hat2_splitMap_spec {ι : Type*} (s : Finset ι) (bin : ι → ℕ) (theta : ι → ℝ)
    (h1 : ℕ → ℕ) (q : ℝ) (hq : 0 < q)
    (hspec : ∀ i : ℕ, ((h1 i : ℝ) / q) = ∑ a ∈ s, split2pt (bin a) (theta a) i)
    (c : ℕ) :
    ((hat2Fn h1 c : ℝ) / (2 * q)) =
      ∑ a ∈ s, split2pt (bin a / 2) (hat2Theta (bin a) (theta a)) c := by
  have h1_eq : (fun i => (h1 i : ℝ)) = fun i => q * ∑ a ∈ s, split2pt (bin a) (theta a) i := by
    ext i
    rw [← hspec i]
    have hq0 : q ≠ 0 := hq.ne'
    field_simp
  rw [hat2Fn_cast, h1_eq, hat2R_smul, hat2R_sum]
  have h2q : 2 * q ≠ 0 := by positivity
  calc
    (q * ∑ a ∈ s, hat2R (split2pt (bin a) (theta a)) c) / (2 * q) =
        (∑ a ∈ s, (2 * split2pt (bin a / 2) (hat2Theta (bin a) (theta a)) c)) / 2 := by
      simp_rw [hat2R_split2pt]
      field_simp
    _ = ∑ a ∈ s, split2pt (bin a / 2) (hat2Theta (bin a) (theta a)) c := by
      rw [← Finset.mul_sum]
      ring

theorem hat4_splitMap_spec {ι : Type*} (s : Finset ι) (bin : ι → ℕ) (theta : ι → ℝ)
    (h1 : ℕ → ℕ) (q : ℝ) (hq : 0 < q)
    (hspec : ∀ i : ℕ, ((h1 i : ℝ) / q) = ∑ a ∈ s, split2pt (bin a) (theta a) i)
    (c : ℕ) :
    ((hat4Fn h1 c : ℝ) / (4 * q)) =
      ∑ a ∈ s, split2pt (bin a / 4) (hat4Theta (bin a) (theta a)) c := by
  have h1_eq : (fun i => (h1 i : ℝ)) = fun i => q * ∑ a ∈ s, split2pt (bin a) (theta a) i := by
    ext i
    rw [← hspec i]
    have hq0 : q ≠ 0 := hq.ne'
    field_simp
  rw [hat4Fn_cast, h1_eq, hat4R_smul, hat4R_sum]
  have h4q : 4 * q ≠ 0 := by positivity
  calc
    (q * ∑ a ∈ s, hat4R (split2pt (bin a) (theta a)) c) / (4 * q) =
        (∑ a ∈ s, (4 * split2pt (bin a / 4) (hat4Theta (bin a) (theta a)) c)) / 4 := by
      simp_rw [hat4R_split2pt]
      field_simp
    _ = ∑ a ∈ s, split2pt (bin a / 4) (hat4Theta (bin a) (theta a)) c := by
      rw [← Finset.mul_sum]
      ring

end

end T784G4.Stage2.HatCoarsen
