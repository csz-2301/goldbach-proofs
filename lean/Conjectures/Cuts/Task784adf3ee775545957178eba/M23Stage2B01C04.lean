import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M21Stage2B01C02

noncomputable section

namespace T784G4.Stage2
section SpecBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
def bin2 (sm : SplitMap) (n : ℕ) : ℕ := sm.bin n / 2
def theta2 (sm : SplitMap) (n : ℕ) : ℝ := (((sm.bin n % 2 : ℕ) : ℝ) + sm.theta n) / 2

def bin4 (sm : SplitMap) (n : ℕ) : ℕ := sm.bin n / 4
def theta4 (sm : SplitMap) (n : ℕ) : ℝ := (((sm.bin n % 4 : ℕ) : ℝ) + sm.theta n) / 4

theorem theta2_bounds (sm : SplitMap) {n : ℕ} (h1 : 41 ≤ n) (h2 : n ≤ B) :
    0 ≤ theta2 sm n ∧ theta2 sm n ≤ 1 := by
  have ht := sm.theta_bounds n h1 h2
  have hm : sm.bin n % 2 ≤ 1 := by omega
  have hmR : ((sm.bin n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ ((sm.bin n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  dsimp [theta2]
  constructor <;> linarith

theorem theta4_bounds (sm : SplitMap) {n : ℕ} (h1 : 41 ≤ n) (h2 : n ≤ B) :
    0 ≤ theta4 sm n ∧ theta4 sm n ≤ 1 := by
  have ht := sm.theta_bounds n h1 h2
  have hm : sm.bin n % 4 ≤ 3 := by omega
  have hmR : ((sm.bin n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ ((sm.bin n % 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  dsimp [theta4]
  constructor <;> linarith

theorem mean2_exact (sm : SplitMap) (n : ℕ) :
    2 * ((bin2 sm n : ℝ) + theta2 sm n) = (sm.bin n : ℝ) + sm.theta n := by
  dsimp [bin2, theta2]
  have hdm : 2 * (sm.bin n / 2) + sm.bin n % 2 = sm.bin n := Nat.div_add_mod (sm.bin n) 2
  have hdmR : (2 : ℝ) * ((sm.bin n / 2 : ℕ) : ℝ) + ((sm.bin n % 2 : ℕ) : ℝ) = (sm.bin n : ℝ) := by
    exact_mod_cast hdm
  linarith

theorem mean4_exact (sm : SplitMap) (n : ℕ) :
    4 * ((bin4 sm n : ℝ) + theta4 sm n) = (sm.bin n : ℝ) + sm.theta n := by
  dsimp [bin4, theta4]
  have hdm : 4 * (sm.bin n / 4) + sm.bin n % 4 = sm.bin n := Nat.div_add_mod (sm.bin n) 4
  have hdmR : (4 : ℝ) * ((sm.bin n / 4 : ℕ) : ℝ) + ((sm.bin n % 4 : ℕ) : ℝ) = (sm.bin n : ℝ) := by
    exact_mod_cast hdm
  linarith

end SpecBridge
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
def L2rem1 : ℕ := 353 * R
end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
def binK (sm : SplitMap) (k : ℕ) (a : Atom B) : ℕ :=
  if k ≤ 3 then sm.bin (atomVal a)
  else if k ≤ 5 then bin2 sm (atomVal a)
  else bin4 sm (atomVal a)

noncomputable def thetaK (sm : SplitMap) (k : ℕ) (a : Atom B) : ℝ :=
  if k ≤ 3 then sm.theta (atomVal a)
  else if k ≤ 5 then theta2 sm (atomVal a)
  else theta4 sm (atomVal a)

noncomputable def mOddK (k U : ℕ) : ℤ :=
  Int.floor (((U : ℝ) - (k * off : ℝ) - deltaK k) / (sK k : ℝ))

noncomputable def alphaOddK (k U : ℕ) : ℝ :=
  ((U : ℝ) - (k * off : ℝ) - deltaK k) / (sK k : ℝ) - (mOddK k U : ℝ)

theorem k1_sum_aux (N : ℕ) (h : ℕ → ℕ) (c : ℝ) :
    ∑ j ∈ range N, (c + (j : ℝ)) * ((h j : ℝ) / 16) =
      (c * (∑ j ∈ range N, (h j : ℝ)) + ∑ j ∈ range N, (j : ℝ) * (h j : ℝ)) / 16 := by
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  apply congrArg (· / (16 : ℝ))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem k1_split2pt_sum_aux (N : ℕ) (c d : ℝ) (sm : SplitMap)
    (hsp : ∀ j < N, ((sm.h1 j : ℝ) / 16) =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (sm.bin (atomVal a)) (sm.theta (atomVal a)) j)
    (hlt_all : ∀ a : Atom B, sm.bin (atomVal a) + 1 < N) :
    ((c - d) * (∑ j ∈ range N, (sm.h1 j : ℝ)) + ∑ j ∈ range N, (j : ℝ) * (sm.h1 j : ℝ)) / 16 =
      ∑ a : Atom B, ((c + (sm.bin (atomVal a) : ℝ) + sm.theta (atomVal a)) - d) := by
  rw [← k1_sum_aux N sm.h1 (c - d)]
  have hrew : ∑ j ∈ range N, (c - d + (j : ℝ)) * ((sm.h1 j : ℝ) / 16) =
      ∑ j ∈ range N, (c - d + (j : ℝ)) *
        ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (sm.bin (atomVal a)) (sm.theta (atomVal a)) j :=
    Finset.sum_congr rfl fun j hj => by rw [hsp j (Finset.mem_range.mp hj)]
  rw [hrew]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hlt := hlt_all a
  unfold T784G4.Stage2.HatCoarsen.split2pt
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have ha1 : ∑ j ∈ range N, (c - d + (j : ℝ)) * (if j = sm.bin (atomVal a) then 1 - sm.theta (atomVal a) else 0) =
      (c - d + (sm.bin (atomVal a) : ℝ)) * (1 - sm.theta (atomVal a)) := by
    rw [Finset.sum_eq_single (sm.bin (atomVal a))]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have ha2 : ∑ j ∈ range N, (c - d + (j : ℝ)) * (if j = sm.bin (atomVal a) + 1 then sm.theta (atomVal a) else 0) =
      (c - d + ((sm.bin (atomVal a) + 1 : ℕ) : ℝ)) * sm.theta (atomVal a) := by
    rw [Finset.sum_eq_single (sm.bin (atomVal a) + 1)]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  rw [ha1, ha2]
  push_cast
  ring

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section FusionCore
open T784G4.Const
open T784G4.Stage2.FusionBridge
def buildDeltaBatchAux (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) :
    ℕ → ℕ → Bool × List ℕ
  | 0, _ => (true, [])
  | rem + 1, b =>
    let cur := buildDeltaBlkReal ctx b1 b2 b4 b
    let rest := buildDeltaBatchAux ctx b1 b2 b4 rem (Nat.add b 1)
    (cur.1 && rest.1, cur.2 :: rest.2)

def buildDeltaBatch (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (nBlks b0 : ℕ) :
    Bool × List ℕ :=
  let ctx := mkS2FusionCtx
  buildDeltaBatchAux ctx b1 b2 b4 nBlks b0

end FusionCore
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkExecB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_m3A (h2 : S2B1H2) : S2B1M3A :=
  let k04 := certPair36 400 false h2.h0 h1_36_4
  let k13 := certPair36 400 false h2.h1 h1_36_3
  let k22 := certPair36 400 false h2.h2 h1_36_2
  let k31 := certPair36 400 false h2.h3 h1_36_1
  let k40 := certPair36 400 false h2.h4 h1_36_0
  let k05 := certPair36 400 false h2.h0 h1_36_5
  let k14 := certPair36 400 false h2.h1 h1_36_4
  let k23 := certPair36 400 false h2.h2 h1_36_3
  { ok := k04.1 && k13.1 && k22.1 && k31.1 && k40.1 && k05.1 && k14.1 && k23.1
    k04 := k04.2, k13 := k13.2, k22 := k22.2, k31 := k31.2
    k40 := k40.2, k05 := k05.2, k14 := k14.2, k23 := k23.2 }

def computeBand1_m3B (h2 : S2B1H2) : S2B1M3B :=
  let k32 := certPair36 400 false h2.h3 h1_36_2
  let k41 := certPair36 400 false h2.h4 h1_36_1
  let k50 := certPair36 400 false h2.h5 h1_36_0
  let k15 := certPair36 234 false h2.h1 h1_36_5
  let k24 := certPair36 234 false h2.h2 h1_36_4
  let k33 := certPair36 234 false h2.h3 h1_36_3
  let k42 := certPair36 234 false h2.h4 h1_36_2
  let k51 := certPair36 234 false h2.h5 h1_36_1
  let k60 := certPair36 234 false h2.h6 h1_36_0
  { ok := k32.1 && k41.1 && k50.1 && k15.1 && k24.1 && k33.1 && k42.1 && k51.1 && k60.1
    k32 := k32.2, k41 := k41.2, k50 := k50.2, k15 := k15.2, k24 := k24.2
    k33 := k33.2, k42 := k42.2, k51 := k51.2, k60 := k60.2 }

def computeBand1_h3_5 (a : S2B1M3A) (b : S2B1M3B) : Bool × ℕ :=
  let s5a := certAddW 36 400 a.k04.2 a.k13.2
  let s5b := certAddW 36 400 s5a.2 a.k22.2
  let s5c := certAddW 36 400 s5b.2 a.k31.2
  let s5d := certAddW 36 400 s5c.2 a.k40.2
  let s5e := certAddW 36 400 s5d.2 a.k05.1
  let s5f := certAddW 36 400 s5e.2 a.k14.1
  let s5g := certAddW 36 400 s5f.2 a.k23.1
  let s5h := certAddW 36 400 s5g.2 b.k32.1
  let s5i := certAddW 36 400 s5h.2 b.k41.1
  let s5j := certAddW 36 400 s5i.2 b.k50.1
  (s5a.1 && s5b.1 && s5c.1 && s5d.1 && s5e.1 && s5f.1 && s5g.1 && s5h.1 && s5i.1 && s5j.1, s5j.2)

def computeBand1_h3_6 (a : S2B1M3A) (b : S2B1M3B) : Bool × ℕ :=
  let s6a := certAddW 36 234 a.k05.2 a.k14.2
  let s6b := certAddW 36 234 s6a.2 a.k23.2
  let s6c := certAddW 36 234 s6b.2 b.k32.2
  let s6d := certAddW 36 234 s6c.2 b.k41.2
  let s6e := certAddW 36 234 s6d.2 b.k50.2
  let s6f := certAddW 36 234 s6e.2 b.k15.1
  let s6g := certAddW 36 234 s6f.2 b.k24.1
  let s6h := certAddW 36 234 s6g.2 b.k33.1
  let s6i := certAddW 36 234 s6h.2 b.k42.1
  let s6j := certAddW 36 234 s6i.2 b.k51.1
  let s6k := certAddW 36 234 s6j.2 b.k60.1
  (s6a.1 && s6b.1 && s6c.1 && s6d.1 && s6e.1 && s6f.1 && s6g.1 && s6h.1 && s6i.1 && s6j.1 && s6k.1, s6k.2)

def pqPair3 (sIdx : ℕ) (pa pb : ℕ × ℕ) : ℕ :=
  let c := pqConvPair pa.1 pa.2 pb.1 pb.2
  pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul sIdx L1h)) c.1 c.2 false

def computeBand1_b3 (h2 : S2B1H2) (h3_4 h3_5 pre3 w3 : ℕ) : ℕ :=
  let p2_0 := pqWordW 36 L1h h2.h0
  let p2_1 := pqWordW 36 L1h h2.h1
  let p2_2 := pqWordW 36 L1h h2.h2
  let p2_3 := pqWordW 36 L1h h2.h3
  let p1_0 := pqWordW 36 L1h h1_36_0
  let p1_1 := pqWordW 36 L1h h1_36_1
  let p1_2 := pqWordW 36 L1h h1_36_2
  let p1_3 := pqWordW 36 L1h h1_36_3
  let b3_pq :=
    Nat.add (pqPair3 0 p2_0 p1_0)
      (Nat.add (pqPair3 1 p2_0 p1_1)
        (Nat.add (pqPair3 2 p2_0 p1_2)
          (Nat.add (pqPair3 3 p2_0 p1_3)
            (Nat.add (pqPair3 1 p2_1 p1_0)
              (Nat.add (pqPair3 2 p2_1 p1_1)
                (Nat.add (pqPair3 3 p2_1 p1_2)
                  (Nat.add (pqPair3 2 p2_2 p1_0)
                    (Nat.add (pqPair3 3 p2_2 p1_1) (pqPair3 3 p2_3 p1_0)))))))))
  let p3_4 := pqWordW 36 L1h h3_4
  let p3_5 := pqWordW 36 pre3 (Nat.land h3_5 (onesMask (Nat.mul 36 pre3)))
  Nat.add
    (Nat.add b3_pq
      (Nat.add (pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul 4 L1h)) p3_4.1 p3_4.2 false)
        (pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul 5 L1h)) p3_5.1 p3_5.2 false)))
    (baseRamp48 3 280 1 36 0 12 false w3)

end ChunkExecB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem buildDeltaBatchAux_length (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (rem b0 : ℕ) :
    (buildDeltaBatchAux ctx b1 b2 b4 rem b0).2.length = rem := by
  induction rem generalizing b0 with
  | zero => rfl
  | succ r ih =>
    unfold buildDeltaBatchAux
    simp only [List.length_cons, ih]

theorem buildDeltaBatchAux_getD (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (rem b0 i : ℕ) (hi : i < rem) :
    (buildDeltaBatchAux ctx b1 b2 b4 rem b0).2.getD i 0 =
      (buildDeltaBlkReal ctx b1 b2 b4 (b0 + i)).2 := by
  induction rem generalizing b0 i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero =>
      unfold buildDeltaBatchAux
      rw [Nat.add_zero]; rfl
    | succ j =>
      unfold buildDeltaBatchAux
      change (buildDeltaBatchAux ctx b1 b2 b4 r (Nat.add b0 1)).2.getD j 0 = _
      have hj : j < r := Nat.lt_of_succ_lt_succ hi
      rw [ih (Nat.add b0 1) j hj]
      have heq : Nat.add b0 1 + j = b0 + (j + 1) := by change b0 + 1 + j = b0 + (j + 1); omega
      exact congrArg (fun k => (buildDeltaBlkReal ctx b1 b2 b4 k).2) heq

theorem buildDeltaBatchAux_ok (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (rem b0 : ℕ) (hok : (buildDeltaBatchAux ctx b1 b2 b4 rem b0).1 = true) :
    ∀ i < rem, (buildDeltaBlkReal ctx b1 b2 b4 (b0 + i)).1 = true := by
  induction rem generalizing b0 with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ r ih =>
    intro i hi
    unfold buildDeltaBatchAux at hok
    rw [Bool.and_eq_true] at hok
    cases i with
    | zero => rw [Nat.add_zero]; exact hok.1
    | succ j =>
      have hj : j < r := Nat.lt_of_succ_lt_succ hi
      have h := ih (Nat.add b0 1) hok.2 j hj
      have heq : Nat.add b0 1 + j = b0 + (j + 1) := by change b0 + 1 + j = b0 + (j + 1); omega
      rwa [heq] at h

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem lor_add_mul_two_pow_mc (a b s : ℕ) (ha : a < 2 ^ s) :
    a ||| (b * 2 ^ s) = a + b * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_or]
  by_cases hp : p < s
  · have h1 : (a + b * 2 ^ s) / 2 ^ p = a / 2 ^ p + b * 2 ^ (s - p) := by
      rw [show 2 ^ s = 2 ^ (s - p) * 2 ^ p by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hp)],
        ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p)]
    have h2 : ((a + b * 2 ^ s) / 2 ^ p) % 2 = (a / 2 ^ p) % 2 := by
      rw [h1, show 2 ^ (s - p) = 2 ^ (s - p - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        ← mul_assoc, Nat.add_mul_mod_self_right]
    rw [Nat.testBit_mul_two_pow, decide_eq_false (by omega), Bool.false_and, Bool.or_false,
      Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, h2]
  · have h1 : (a + b * 2 ^ s) / 2 ^ p = b / 2 ^ (p - s) := by
      rw [show 2 ^ p = 2 ^ s * 2 ^ (p - s) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
        Nat.div_eq_of_lt ha, zero_add]
    rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Bool.false_or, Nat.testBit_mul_two_pow, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h1]

theorem lor_shift_word_concat (w M K : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < M, f i < 2 ^ w) :
    Nat.lor (word (2 ^ w) M f) (Nat.shiftLeft (word (2 ^ w) K g) (Nat.mul w M)) =
      word (2 ^ w) (M + K) (fun i => if i < M then f i else g (i - M)) := by
  change (word (2 ^ w) M f) ||| ((word (2 ^ w) K g) <<< (w * M)) = _
  have hlt : word (2 ^ w) M f < 2 ^ (w * M) := word_lt w M f hf
  rw [Nat.shiftLeft_eq, lor_add_mul_two_pow_mc _ _ _ hlt, word_split, ← pow_mul, mul_comm (2 ^ (w * M))]
  have h1 : word (2 ^ w) M (fun i => if i < M then f i else g (i - M)) = word (2 ^ w) M f :=
    word_congr _ _ fun i hi => by simp [hi]
  have h2 : word (2 ^ w) K (fun r => if M + r < M then f (M + r) else g (M + r - M)) = word (2 ^ w) K g :=
    word_congr _ _ fun r _ => by
      have hnot : ¬ (M + r < M) := by omega
      simp [hnot]
  rw [h1, h2]

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem packWin16_masks (wSrc wDst pShift : ℕ)
    (hwD : 0 < wDst) (hwSD : wDst ≤ wSrc) (hp : pShift < wSrc) :
    ((if Nat.beq pShift 0 then 0
        else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1)) =
      (if Nat.beq pShift 0 then 0 else rep wSrc 65536 ((1 <<< pShift) - 1))) ∧
    (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1) =
      rep wSrc 65536 ((1 <<< (wSrc - pShift)) - 1)) ∧
    (T784G4.Stage2.FusionBridge.rep2T wSrc 16
        (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst) =
      rep wSrc 65536 (((1 <<< (wSrc - wDst)) - 1) <<< wDst)) ∧
    (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)) =
      rep wSrc 65536 (1 <<< (wSrc - 1))) := by
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have hfb_rep : ∀ (w n v : ℕ), T784G4.Stage2.FusionBridge.rep w n v = rep w n v := fun _ _ _ => rfl
  have hwPos : 0 < wSrc := Nat.lt_of_lt_of_le hwD hwSD
  have h1le2 : (1 : ℕ) ≤ 2 := by norm_num
  have h1lt2 : (1 : ℕ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h
    · rfl
    · have hv : (1 <<< pShift) - 1 < 2 ^ wSrc := by
        rw [Nat.one_shiftLeft]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos pShift) Nat.zero_lt_one)
          (Nat.pow_le_pow_right h1le2 (Nat.le_of_lt hp))
      have ht := T784G4.Stage2.FusionBridge.rep2T_eq_rep 16 wSrc ((1 <<< pShift) - 1) hwPos hv
      rw [h16, hfb_rep] at ht
      rw [show Nat.sub (Nat.shiftLeft 1 pShift) 1 = (1 <<< pShift) - 1 from rfl]
      exact ht
  · have hv : (1 <<< (wSrc - pShift)) - 1 < 2 ^ wSrc := by
      rw [Nat.one_shiftLeft]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
        (Nat.pow_le_pow_right h1le2 (Nat.sub_le wSrc pShift))
    have ht := T784G4.Stage2.FusionBridge.rep2T_eq_rep 16 wSrc ((1 <<< (wSrc - pShift)) - 1) hwPos hv
    rw [h16, hfb_rep] at ht
    rw [show Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1 = (1 <<< (wSrc - pShift)) - 1 from rfl]
    exact ht
  · have hv : (((1 <<< (wSrc - wDst)) - 1) <<< wDst) < 2 ^ wSrc := by
      rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
      have h1 : (2 ^ (wSrc - wDst) - 1) * 2 ^ wDst < 2 ^ (wSrc - wDst) * 2 ^ wDst :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) (Nat.two_pow_pos _)
      rwa [← pow_add, Nat.sub_add_cancel hwSD] at h1
    have ht := T784G4.Stage2.FusionBridge.rep2T_eq_rep 16 wSrc (((1 <<< (wSrc - wDst)) - 1) <<< wDst) hwPos hv
    rw [h16, hfb_rep] at ht
    rw [show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst =
      (((1 <<< (wSrc - wDst)) - 1) <<< wDst) from rfl]
    exact ht
  · have hv : (1 <<< (wSrc - 1)) < 2 ^ wSrc := by
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right h1lt2 (Nat.sub_lt hwPos Nat.zero_lt_one)
    have ht := T784G4.Stage2.FusionBridge.rep2T_eq_rep 16 wSrc (1 <<< (wSrc - 1)) hwPos hv
    rw [h16, hfb_rep] at ht
    rw [show Nat.shiftLeft 1 (Nat.sub wSrc 1) = (1 <<< (wSrc - 1)) from rfl]
    exact ht

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section BaseRampSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert T784.DeMoivreJensen
open T784G4.Const hiding word
open scoped BigOperators
theorem mainOddK_split_base (sm : SplitMap) (k s winOff : ℕ)
    (hsK : sK k = s) (hk8 : k ≤ 8) (halign : k * off + s * winOff = jMin - 48) (hwin : winOff ≤ nK k) :
    mainOddK sm k jMin =
      (∑ j ∈ range winOff, (((k * off + s * j : ℕ) : ℝ) - deltaK k) * wK sm k j) +
      (∑ j ∈ range (nK k),
        if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
          (((k * off + s * j : ℕ) : ℝ) - deltaK k) *
            ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j
        else 0) := by
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k ≤ 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  unfold mainOddK
  rw [hsK, show nK k = winOff + (nK k - winOff) by omega, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range winOff, (((k * off + s * j : ℕ) : ℝ) - deltaK k) *
        ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j =
      ∑ j ∈ range winOff, (((k * off + s * j : ℕ) : ℝ) - deltaK k) * wK sm k j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < winOff := Finset.mem_range.mp hj
    have hrm : ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) = 1 := by
      unfold ramp L
      rw [show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num]
      have hle : ((k * off + s * j : ℕ) : ℝ) ≤ (jMin : ℝ) - 48 := by
        have hlt : k * off + s * j ≤ jMin - 48 := by
          have : s * j ≤ s * winOff := Nat.mul_le_mul_left s hj'.le; omega
        have h48 : 48 ≤ jMin := by decide
        have : ((k * off + s * j : ℕ) : ℝ) ≤ ((jMin - 48 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub h48, show ((48 : ℕ) : ℝ) = (48 : ℝ) by norm_num] at this; exact this
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [hrm, mul_one]
  have h2 : ∑ j ∈ range winOff, (if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
        (((k * off + s * j : ℕ) : ℝ) - deltaK k) *
          ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < winOff := Finset.mem_range.mp hj
    have hs_pos : 0 < s := by rw [← hsK]; unfold sK; split_ifs <;> norm_num
    have : k * off + s * j < jMin - 48 := by
      have : s * j < s * winOff := Nat.mul_lt_mul_of_pos_left hj' hs_pos; omega
    simp [show ¬ (jMin - 48 ≤ k * off + s * j) by omega]
  have h3 : ∑ j ∈ range (nK k - winOff), (((k * off + s * (winOff + j) : ℕ) : ℝ) - deltaK k) *
        ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * (winOff + j) : ℕ) : ℝ) * wK sm k (winOff + j) =
      ∑ j ∈ range (nK k - winOff), if jMin - 48 ≤ k * off + s * (winOff + j) ∧ k * off + s * (winOff + j) ≤ jMin then
        (((k * off + s * (winOff + j) : ℕ) : ℝ) - deltaK k) *
          ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * (winOff + j) : ℕ) : ℝ) * wK sm k (winOff + j) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : jMin - 48 ≤ k * off + s * (winOff + j) := by
      have : s * winOff ≤ s * (winOff + j) := Nat.mul_le_mul_left s (Nat.le_add_right _ _); omega
    by_cases hle : k * off + s * (winOff + j) ≤ jMin
    · simp [hge, hle]
    · simp only [hge, hle, and_false, ↓reduceIte]
      have hgt : (jMin : ℝ) - deltaK k ≤ ((k * off + s * (winOff + j) : ℕ) : ℝ) := by
        have : ((jMin : ℕ) : ℝ) ≤ ((k * off + s * (winOff + j) : ℕ) : ℝ) := by exact_mod_cast (by omega : jMin ≤ k * off + s * (winOff + j))
        linarith
      have hrm : ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * (winOff + j) : ℕ) : ℝ) = 0 := by
        unfold ramp L; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
      rw [hrm, mul_zero, zero_mul]
  rw [h1, h2, zero_add, h3]

theorem mainEvenK_split_base (sm : SplitMap) (k s winOff : ℕ)
    (hsK : sK k = s) (hk8 : k ≤ 8) (halign : k * off + s * winOff = jMin - 48) (hwin : winOff ≤ nK k) :
    mainEvenK sm k jMin =
      (∑ j ∈ range winOff, (((k * off + s * j : ℕ) : ℝ) + deltaK k) * wK sm k j) +
      (∑ j ∈ range (nK k),
        if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
          (((k * off + s * j : ℕ) : ℝ) + deltaK k) *
            ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j
        else 0) := by
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k ≤ 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  unfold mainEvenK
  rw [hsK, show nK k = winOff + (nK k - winOff) by omega, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range winOff, (((k * off + s * j : ℕ) : ℝ) + deltaK k) *
        ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j =
      ∑ j ∈ range winOff, (((k * off + s * j : ℕ) : ℝ) + deltaK k) * wK sm k j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < winOff := Finset.mem_range.mp hj
    have hrm : ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) = 1 := by
      unfold ramp L
      rw [show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num]
      have hle : ((k * off + s * j : ℕ) : ℝ) ≤ (jMin : ℝ) - 48 := by
        have hlt : k * off + s * j ≤ jMin - 48 := by
          have : s * j ≤ s * winOff := Nat.mul_le_mul_left s hj'.le; omega
        have h48 : 48 ≤ jMin := by decide
        have : ((k * off + s * j : ℕ) : ℝ) ≤ ((jMin - 48 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub h48, show ((48 : ℕ) : ℝ) = (48 : ℝ) by norm_num] at this; exact this
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [hrm, mul_one]
  have h2 : ∑ j ∈ range winOff, (if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
        (((k * off + s * j : ℕ) : ℝ) + deltaK k) *
          ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < winOff := Finset.mem_range.mp hj
    have hs_pos : 0 < s := by rw [← hsK]; unfold sK; split_ifs <;> norm_num
    have : k * off + s * j < jMin - 48 := by
      have : s * j < s * winOff := Nat.mul_lt_mul_of_pos_left hj' hs_pos; omega
    simp [show ¬ (jMin - 48 ≤ k * off + s * j) by omega]
  have h3 : ∑ j ∈ range (nK k - winOff), (((k * off + s * (winOff + j) : ℕ) : ℝ) + deltaK k) *
        ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * (winOff + j) : ℕ) : ℝ) * wK sm k (winOff + j) =
      ∑ j ∈ range (nK k - winOff), if jMin - 48 ≤ k * off + s * (winOff + j) ∧ k * off + s * (winOff + j) ≤ jMin then
        (((k * off + s * (winOff + j) : ℕ) : ℝ) + deltaK k) *
          ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * (winOff + j) : ℕ) : ℝ) * wK sm k (winOff + j) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : jMin - 48 ≤ k * off + s * (winOff + j) := by
      have : s * winOff ≤ s * (winOff + j) := Nat.mul_le_mul_left s (Nat.le_add_right _ _); omega
    by_cases hle : k * off + s * (winOff + j) ≤ jMin
    · simp [hge, hle]
    · simp only [hge, hle, and_false, ↓reduceIte]
      have hgt : (jMin : ℝ) + deltaK k ≤ ((k * off + s * (winOff + j) : ℕ) : ℝ) := by
        have : ((jMin + 1 : ℕ) : ℝ) ≤ ((k * off + s * (winOff + j) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : jMin + 1 ≤ k * off + s * (winOff + j))
        rw [Nat.cast_add, Nat.cast_one] at this; linarith
      have hrm : ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * (winOff + j) : ℕ) : ℝ) = 0 := by
        unfold ramp L; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
      rw [hrm, mul_zero, zero_mul]
  rw [h1, h2, zero_add, h3]

end BaseRampSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem conv_eq_range (fa fb : ℕ → ℕ) (n m j : ℕ) :
    conv fa fb n m j = ∑ u ∈ range (j + 1), if u < n ∧ j - u < m then fa u * fb (j - u) else 0 := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (if x < n then fa x else 0) * (if y < m then fb y else 0))]
  refine Finset.sum_congr rfl fun u _ => by by_cases h1 : u < n <;> by_cases h2 : j - u < m <;> simp [h1, h2]

theorem conv_trunc_prefix (fa fb : ℕ → ℕ) (L L' j : ℕ) (hL : L' ≤ L) (hj : j < L') :
    conv fa fb L L j = conv fa fb L' L' j := by
  rw [conv_eq_range, conv_eq_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [show u < L by omega, show j - u < L by omega, show u < L' by omega, show j - u < L' by omega,
    and_self, ↓reduceIte]

theorem poly_mul_c1 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => Q.coeff u) L L (L + i) +
      conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
      conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 1 i hL hi
  simp only [show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 1 - 0 = 1 by rfl,
    show 1 - 1 - 0 = 0 by rfl] at h
  linarith

theorem poly_mul_c1_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => P.coeff u) L L (L + i) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L i := by
  have h := poly_mul_c1 P P L i hL hi
  have hsym : conv (fun u => P.coeff (L + u)) (fun u => P.coeff u) L L i =
      conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L i := by
    rw [conv_eq_range, conv_eq_range]
    rw [← Finset.sum_range_reflect (fun u => if u < L ∧ i - u < L then P.coeff u * P.coeff (L + (i - u)) else 0) (i + 1)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp only [show i + 1 - 1 - u = i - u by omega, show i - (i - u) = u by omega,
      show i - u < L by omega, show u < L by omega, and_self, ↓reduceIte]
    ring
  rw [h, hsym]; ring

theorem s2band4_ok4 (b : Bool) (bs : ℤ) (w6 w7 w8 : ℕ) :
    ({ ok4 := b, base4 := bs, w6 := w6, w7 := w7, w8 := w8 } : S2Band4Out).ok4 = b := rfl

theorem packBase_elim_aux (y : S2B4C678) (okPrev : Bool) (P : S2Band4Out → Prop)
    (h : ∀ (pre6 w6Raw w7Raw : ℕ) (w6c w7c w8c : Bool × ℕ) (pq6_0 pq6_1 : ℕ × ℕ) (b6 : ℕ) (pq7_0 : ℕ × ℕ) (b7 : ℕ),
      pre6 = Nat.sub winOff6 L4h →
      w6Raw = slice2ChunksW 60 L4h pre6 winLen4 y.c6_1 0 →
      w7Raw = slice2ChunksW 60 L4h winOff7 winLen4 y.c7_0 y.c7_1 →
      w6c = packWin16 60 36 22 true winLen4 w6Raw →
      w7c = packWin16 60 32 26 false winLen4 w7Raw →
      w8c = packWin16 60 32 32 true winLen8 y.c8_0 →
      pq6_0 = pqWordW 60 L4h y.c6_0 →
      pq6_1 = pqWordW 60 pre6 (Nat.land y.c6_1 (onesMask (Nat.mul 60 pre6))) →
      b6 = Nat.add (Nat.add (pqBaseTerm 6 140 4 36 (Nat.mul 6 off) pq6_0.1 pq6_0.2 true)
        (pqBaseTerm 6 140 4 36 (Nat.add (Nat.mul 6 off) (Nat.mul 4 L4h)) pq6_1.1 pq6_1.2 true))
        (baseRamp48 6 140 4 36 22 36 true w6c.2) →
      pq7_0 = pqWordW 60 winOff7 (Nat.land y.c7_0 (onesMask (Nat.mul 60 winOff7))) →
      b7 = Nat.add (pqBaseTerm 7 120 4 42 (Nat.mul 7 off) pq7_0.1 pq7_0.2 false)
        (baseRamp48 7 120 4 32 26 42 false w7c.2) →
      P { ok4 := okPrev && y.ok && w6c.1 && w7c.1 && w8c.1
          base4 := (b7 : ℤ) - (b6 : ℤ), w6 := w6c.2, w7 := w7c.2, w8 := w8c.2 }) :
    P (computeBand4_packBase y okPrev) := by
  let pre6 := Nat.sub winOff6 L4h
  let w6Raw := slice2ChunksW 60 L4h pre6 winLen4 y.c6_1 0
  let w7Raw := slice2ChunksW 60 L4h winOff7 winLen4 y.c7_0 y.c7_1
  let w6c := packWin16 60 36 22 true winLen4 w6Raw
  let w7c := packWin16 60 32 26 false winLen4 w7Raw
  let w8c := packWin16 60 32 32 true winLen8 y.c8_0
  let pq6_0 := pqWordW 60 L4h y.c6_0
  let pq6_1 := pqWordW 60 pre6 (Nat.land y.c6_1 (onesMask (Nat.mul 60 pre6)))
  let b6 := Nat.add (Nat.add (pqBaseTerm 6 140 4 36 (Nat.mul 6 off) pq6_0.1 pq6_0.2 true)
    (pqBaseTerm 6 140 4 36 (Nat.add (Nat.mul 6 off) (Nat.mul 4 L4h)) pq6_1.1 pq6_1.2 true))
    (baseRamp48 6 140 4 36 22 36 true w6c.2)
  let pq7_0 := pqWordW 60 winOff7 (Nat.land y.c7_0 (onesMask (Nat.mul 60 winOff7)))
  let b7 := Nat.add (pqBaseTerm 7 120 4 42 (Nat.mul 7 off) pq7_0.1 pq7_0.2 false)
    (baseRamp48 7 120 4 32 26 42 false w7c.2)
  exact h pre6 w6Raw w7Raw w6c w7c w8c pq6_0 pq6_1 b6 pq7_0 b7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem packBase_ok4_split (y : S2B4C678) (okPrev : Bool)
    (hok : (computeBand4_packBase y okPrev).ok4 = true) : okPrev = true ∧ y.ok = true := by
  revert hok
  refine packBase_elim_aux y okPrev (fun z => z.ok4 = true → okPrev = true ∧ y.ok = true) ?_
  intro _ _ _ w6c w7c w8c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
  rw [s2band4_ok4] at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨hok.1.1.1.1, hok.1.1.1.2⟩

end Band4SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2SpecSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
def PairSpec36 (L : ℕ) (fa fb : ℕ → ℕ) (p : ℕ × ℕ) : Prop :=
  (∀ j < 2 * L, conv fa fb L L j < 2 ^ 36) ∧
  p.1 = word (2 ^ 36) L (fun j => conv fa fb L L j) ∧
  p.2 = word (2 ^ 36) L (fun j => conv fa fb L L (L + j))

def M2ASpecP (P : ℕ[X]) (a : S2B1M2A) : Prop :=
  PairSpec36 L1h (fun u => P.coeff u) (fun u => P.coeff u) a.m00 ∧
  PairSpec36 L1h (fun u => P.coeff u) (fun u => P.coeff (L1h + u)) a.m01 ∧
  PairSpec36 L1h (fun u => P.coeff u) (fun u => P.coeff (2 * L1h + u)) a.m02 ∧
  PairSpec36 L1h (fun u => P.coeff u) (fun u => P.coeff (3 * L1h + u)) a.m03 ∧
  PairSpec36 L1h (fun u => P.coeff u) (fun u => P.coeff (4 * L1h + u)) a.m04 ∧
  PairSpec36 L1h (fun u => P.coeff u) (fun u => P.coeff (5 * L1h + u)) a.m05 ∧
  PairSpec36 L1h (fun u => P.coeff (L1h + u)) (fun u => P.coeff (L1h + u)) a.m11 ∧
  PairSpec36 L1h (fun u => P.coeff (L1h + u)) (fun u => P.coeff (2 * L1h + u)) a.m12

def M2BSpecP (P : ℕ[X]) (b : S2B1M2B) : Prop :=
  PairSpec36 L1h (fun u => P.coeff (L1h + u)) (fun u => P.coeff (3 * L1h + u)) b.m13 ∧
  PairSpec36 L1h (fun u => P.coeff (L1h + u)) (fun u => P.coeff (4 * L1h + u)) b.m14 ∧
  PairSpec36 L1h (fun u => P.coeff (L1h + u)) (fun u => P.coeff (5 * L1h + u)) b.m15 ∧
  PairSpec36 L1h (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) b.m22 ∧
  PairSpec36 L1h (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) b.m23 ∧
  PairSpec36 L1h (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) b.m24 ∧
  PairSpec36 (353 * R) (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (5 * L1h + u)) b.m25 ∧
  PairSpec36 L1h (fun u => P.coeff (3 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) b.m33 ∧
  PairSpec36 (353 * R) (fun u => P.coeff (3 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) b.m34

end Band1K2SpecSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A0
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
def M3ASpecP (P : ℕ[X]) (a : S2B1M3A) : Prop :=
  PairSpec36 L1h (fun u => (P ^ 2).coeff u) (fun u => P.coeff (4 * L1h + u)) a.k04 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (3 * L1h + u)) a.k13 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) a.k22 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (L1h + u)) a.k31 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff u) a.k40 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff u) (fun u => P.coeff (5 * L1h + u)) a.k05 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (4 * L1h + u)) a.k14 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) a.k23

def M3BSpecP (P : ℕ[X]) (b : S2B1M3B) : Prop :=
  PairSpec36 L1h (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) b.k32 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff (L1h + u)) b.k41 ∧
  PairSpec36 L1h (fun u => (P ^ 2).coeff (5 * L1h + u)) (fun u => P.coeff u) b.k50 ∧
  PairSpec36 (234 * R) (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (5 * L1h + u)) b.k15 ∧
  PairSpec36 (234 * R) (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) b.k24 ∧
  PairSpec36 (234 * R) (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) b.k33 ∧
  PairSpec36 (234 * R) (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) b.k42 ∧
  PairSpec36 (234 * R) (fun u => (P ^ 2).coeff (5 * L1h + u)) (fun u => P.coeff (L1h + u)) b.k51 ∧
  PairSpec36 (234 * R) (fun u => (P ^ 2).coeff (6 * L1h + u)) (fun u => P.coeff u) b.k60

end Band1K3A0
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A1
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_m3A_elim (h2 : S2B1H2) (Q : S2B1M3A → Prop)
    (h : ∀ (k04 k13 k22 k31 k40 k05 k14 k23 : Bool × ℕ × ℕ),
      k04 = certPair36 400 false h2.h0 h1_36_4 →
      k13 = certPair36 400 false h2.h1 h1_36_3 →
      k22 = certPair36 400 false h2.h2 h1_36_2 →
      k31 = certPair36 400 false h2.h3 h1_36_1 →
      k40 = certPair36 400 false h2.h4 h1_36_0 →
      k05 = certPair36 400 false h2.h0 h1_36_5 →
      k14 = certPair36 400 false h2.h1 h1_36_4 →
      k23 = certPair36 400 false h2.h2 h1_36_3 →
      Q (S2B1M3A.mk (k04.1 && k13.1 && k22.1 && k31.1 && k40.1 && k05.1 && k14.1 && k23.1)
        k04.2 k13.2 k22.2 k31.2 k40.2 k05.2 k14.2 k23.2)) :
    Q (computeBand1_m3A h2) := by
  let k04 := certPair36 400 false h2.h0 h1_36_4
  let k13 := certPair36 400 false h2.h1 h1_36_3
  let k22 := certPair36 400 false h2.h2 h1_36_2
  let k31 := certPair36 400 false h2.h3 h1_36_1
  let k40 := certPair36 400 false h2.h4 h1_36_0
  let k05 := certPair36 400 false h2.h0 h1_36_5
  let k14 := certPair36 400 false h2.h1 h1_36_4
  let k23 := certPair36 400 false h2.h2 h1_36_3
  exact h k04 k13 k22 k31 k40 k05 k14 k23 rfl rfl rfl rfl rfl rfl rfl rfl

theorem computeBand1_m3B_elim (h2 : S2B1H2) (Q : S2B1M3B → Prop)
    (h : ∀ (k32 k41 k50 k15 k24 k33 k42 k51 k60 : Bool × ℕ × ℕ),
      k32 = certPair36 400 false h2.h3 h1_36_2 →
      k41 = certPair36 400 false h2.h4 h1_36_1 →
      k50 = certPair36 400 false h2.h5 h1_36_0 →
      k15 = certPair36 234 false h2.h1 h1_36_5 →
      k24 = certPair36 234 false h2.h2 h1_36_4 →
      k33 = certPair36 234 false h2.h3 h1_36_3 →
      k42 = certPair36 234 false h2.h4 h1_36_2 →
      k51 = certPair36 234 false h2.h5 h1_36_1 →
      k60 = certPair36 234 false h2.h6 h1_36_0 →
      Q (S2B1M3B.mk (k32.1 && k41.1 && k50.1 && k15.1 && k24.1 && k33.1 && k42.1 && k51.1 && k60.1)
        k32.2 k41.2 k50.2 k15.2 k24.2 k33.2 k42.2 k51.2 k60.2)) :
    Q (computeBand1_m3B h2) := by
  let k32 := certPair36 400 false h2.h3 h1_36_2
  let k41 := certPair36 400 false h2.h4 h1_36_1
  let k50 := certPair36 400 false h2.h5 h1_36_0
  let k15 := certPair36 234 false h2.h1 h1_36_5
  let k24 := certPair36 234 false h2.h2 h1_36_4
  let k33 := certPair36 234 false h2.h3 h1_36_3
  let k42 := certPair36 234 false h2.h4 h1_36_2
  let k51 := certPair36 234 false h2.h5 h1_36_1
  let k60 := certPair36 234 false h2.h6 h1_36_0
  exact h k32 k41 k50 k15 k24 k33 k42 k51 k60 rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band1K3A1
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_h3_5_elim (a : S2B1M3A) (b : S2B1M3B) (Q : Bool × ℕ → Prop)
    (h : ∀ s5a s5b s5c s5d s5e s5f s5g s5h s5i s5j : Bool × ℕ,
      s5a = certAddW 36 400 a.k04.2 a.k13.2 →
      s5b = certAddW 36 400 s5a.2 a.k22.2 →
      s5c = certAddW 36 400 s5b.2 a.k31.2 →
      s5d = certAddW 36 400 s5c.2 a.k40.2 →
      s5e = certAddW 36 400 s5d.2 a.k05.1 →
      s5f = certAddW 36 400 s5e.2 a.k14.1 →
      s5g = certAddW 36 400 s5f.2 a.k23.1 →
      s5h = certAddW 36 400 s5g.2 b.k32.1 →
      s5i = certAddW 36 400 s5h.2 b.k41.1 →
      s5j = certAddW 36 400 s5i.2 b.k50.1 →
      Q (s5a.1 && s5b.1 && s5c.1 && s5d.1 && s5e.1 && s5f.1 && s5g.1 && s5h.1 && s5i.1 && s5j.1, s5j.2)) :
    Q (computeBand1_h3_5 a b) := by
  let s5a := certAddW 36 400 a.k04.2 a.k13.2
  let s5b := certAddW 36 400 s5a.2 a.k22.2
  let s5c := certAddW 36 400 s5b.2 a.k31.2
  let s5d := certAddW 36 400 s5c.2 a.k40.2
  let s5e := certAddW 36 400 s5d.2 a.k05.1
  let s5f := certAddW 36 400 s5e.2 a.k14.1
  let s5g := certAddW 36 400 s5f.2 a.k23.1
  let s5h := certAddW 36 400 s5g.2 b.k32.1
  let s5i := certAddW 36 400 s5h.2 b.k41.1
  let s5j := certAddW 36 400 s5i.2 b.k50.1
  exact h s5a s5b s5c s5d s5e s5f s5g s5h s5i s5j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem computeBand1_h3_6_elim (a : S2B1M3A) (b : S2B1M3B) (Q : Bool × ℕ → Prop)
    (h : ∀ s6a s6b s6c s6d s6e s6f s6g s6h s6i s6j s6k : Bool × ℕ,
      s6a = certAddW 36 234 a.k05.2 a.k14.2 →
      s6b = certAddW 36 234 s6a.2 a.k23.2 →
      s6c = certAddW 36 234 s6b.2 b.k32.2 →
      s6d = certAddW 36 234 s6c.2 b.k41.2 →
      s6e = certAddW 36 234 s6d.2 b.k50.2 →
      s6f = certAddW 36 234 s6e.2 b.k15.1 →
      s6g = certAddW 36 234 s6f.2 b.k24.1 →
      s6h = certAddW 36 234 s6g.2 b.k33.1 →
      s6i = certAddW 36 234 s6h.2 b.k42.1 →
      s6j = certAddW 36 234 s6i.2 b.k51.1 →
      s6k = certAddW 36 234 s6j.2 b.k60.1 →
      Q (s6a.1 && s6b.1 && s6c.1 && s6d.1 && s6e.1 && s6f.1 && s6g.1 && s6h.1 && s6i.1 && s6j.1 && s6k.1, s6k.2)) :
    Q (computeBand1_h3_6 a b) := by
  let s6a := certAddW 36 234 a.k05.2 a.k14.2
  let s6b := certAddW 36 234 s6a.2 a.k23.2
  let s6c := certAddW 36 234 s6b.2 b.k32.2
  let s6d := certAddW 36 234 s6c.2 b.k41.2
  let s6e := certAddW 36 234 s6d.2 b.k50.2
  let s6f := certAddW 36 234 s6e.2 b.k15.1
  let s6g := certAddW 36 234 s6f.2 b.k24.1
  let s6h := certAddW 36 234 s6g.2 b.k33.1
  let s6i := certAddW 36 234 s6h.2 b.k42.1
  let s6j := certAddW 36 234 s6i.2 b.k51.1
  let s6k := certAddW 36 234 s6j.2 b.k60.1
  exact h s6a s6b s6c s6d s6e s6f s6g s6h s6i s6j s6k rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band1K3A2
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarSumLen_eq_sum (s w idxBase len U win : ℕ) :
    scalarSumLen s w idxBase len U win =
      ∑ d ∈ range len, readFineAt s w idxBase (U - d) win := by
  unfold scalarSumLen
  have hgo : ∀ (n acc : ℕ), scalarSumLen.go s w idxBase U win n acc =
      acc + ∑ d ∈ range n, readFineAt s w idxBase (U - d) win := by
    intro n
    induction n with
    | zero => intro acc; simp [scalarSumLen.go]
    | succ m ih =>
      intro acc; unfold scalarSumLen.go; rw [ih, Finset.sum_range_succ]
      change acc + readFineAt s w idxBase (U - m) win + _ = _; ring
  simpa using hgo len 0

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section PenEvenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarSumLen_add (s w idxBase a b U win : ℕ) :
    scalarSumLen s w idxBase (a + b) U win =
      scalarSumLen s w idxBase a U win + scalarSumLen s w idxBase b (U - a) win := by
  rw [scalarSumLen_eq_sum, scalarSumLen_eq_sum, scalarSumLen_eq_sum, Finset.sum_range_add]
  refine congrArg (∑ d ∈ range a, readFineAt s w idxBase (U - d) win + ·) ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  exact congrArg (fun p => readFineAt s w idxBase p win) (by omega)

end PenEvenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem int_floor_sub_bounds (a δ : ℝ) (s : ℕ) (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let m : ℤ := Int.floor ((a - δ) / (s : ℝ))
    a - (s : ℝ) < ((s : ℤ) * m : ℝ) + 1 ∧ ((s : ℤ) * m : ℝ) < a := by
  intro m
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hfl := Int.floor_le ((a - δ) / (s : ℝ))
  have hlt := Int.lt_floor_add_one ((a - δ) / (s : ℝ))
  have h1 : ((s : ℤ) * m : ℝ) ≤ a - δ := by
    push_cast; rw [mul_comm]; exact (le_div_iff₀ hsR).mp hfl
  have h2 : a - δ < ((s : ℤ) * (m + 1) : ℝ) := by
    push_cast; rw [mul_comm]; exact (div_lt_iff₀ hsR).mp hlt
  push_cast at h1 h2 ⊢
  constructor <;> linarith

theorem penOdd_hm_bounds (k s U : ℕ) (hs_pos : 0 < s) (hsK : sK k = s)
    (hk2 : 2 ≤ k) (hk8 : k ≤ 8) :
    (U : ℤ) - (k * off : ℤ) - (s : ℤ) ≤ (s : ℤ) * mOddK k U ∧
      (s : ℤ) * mOddK k U ≤ (U : ℤ) - (k * off : ℤ) - 1 := by
  have hδ0 : 0 < deltaK k := by
    unfold deltaK eps1
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have hδ1 : deltaK k < 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8
    linarith
  have hm : mOddK k U = Int.floor (((U : ℝ) - (k * off : ℝ) - deltaK k) / (s : ℝ)) := by
    unfold mOddK; rw [hsK]
  have hb := int_floor_sub_bounds ((U : ℝ) - (k * off : ℝ)) (deltaK k) s hs_pos hδ0 hδ1
  dsimp only at hb
  rw [← hm] at hb
  constructor
  · have hcast : (((U : ℤ) - (k * off : ℤ) - (s : ℤ) : ℤ) : ℝ) < (((s : ℤ) * mOddK k U + 1 : ℤ) : ℝ) := by
      simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, sub_eq_add_neg, add_assoc] using hb.1
    have hltZ : (U : ℤ) - (k * off : ℤ) - (s : ℤ) < (s : ℤ) * mOddK k U + 1 := Int.cast_lt.mp hcast
    omega
  · have hcast : (((s : ℤ) * mOddK k U : ℤ) : ℝ) < (((U : ℤ) - (k * off : ℤ) : ℤ) : ℝ) := by
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hb.2
    have hltZ : (s : ℤ) * mOddK k U < (U : ℤ) - (k * off : ℤ) := Int.cast_lt.mp hcast
    omega

theorem sum_filter_le_scalarSumLen (k s w idxBase win A lo hi : ℕ)
    (hs_pos : 0 < s) (hlo : A ≤ lo + 47) (hhi : hi ≤ A) :
    (∑ j ∈ range (nK k),
      if lo ≤ k * off + s * j ∧ k * off + s * j ≤ hi
      then readFineAt s w idxBase (k * off + s * j) win else 0) ≤
    scalarSumLen s w idxBase 48 A win := by
  rw [scalarSumLen_eq_sum, ← Finset.sum_filter]
  set S := (range (nK k)).filter (fun j => lo ≤ k * off + s * j ∧ k * off + s * j ≤ hi)
  have hinj : Set.InjOn (fun j => A - (k * off + s * j)) (S : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have : s * a = s * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hs_pos this
  have hsub : S.image (fun j => A - (k * off + s * j)) ⊆ range 48 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  calc ∑ j ∈ S, readFineAt s w idxBase (k * off + s * j) win
      = ∑ j ∈ S, readFineAt s w idxBase (A - (A - (k * off + s * j))) win := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        exact congrArg (fun p => readFineAt s w idxBase p win) (by omega)
    _ = ∑ d ∈ S.image (fun j => A - (k * off + s * j)), readFineAt s w idxBase (A - d) win :=
        (Finset.sum_image (f := fun d => readFineAt s w idxBase (A - d) win) hinj).symm
    _ ≤ ∑ d ∈ range 48, readFineAt s w idxBase (A - d) win :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

end PenDomA
end T784G4.Stage2
namespace T784G4.Stage2
section TelePrepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarOddMCur_eq (k s w idxBase U win : ℕ) (hge : idxBase + 5 ≤ U) :
    scalarOddMCur k s w idxBase U win =
      (65536 * (∑ d ∈ range 6, (U - d) * readFineAt s w idxBase (U - d) win) -
       2049 * k * (∑ d ∈ range 6, readFineAt s w idxBase (U - d) win)) / 65536 := by
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hadd_n : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hshr : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => by
    change a >>> b = a / 2 ^ b; exact Nat.shiftRight_eq_div_pow a b
  have hshl : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := fun a b => by
    change a <<< b = a * 2 ^ b; exact Nat.shiftLeft_eq a b
  unfold scalarOddMCur
  have hgo : ∀ (n sXW sW : ℕ), n ≤ 6 →
      scalarOddMCur.go s w idxBase U win n sXW sW =
      (sXW + ∑ d ∈ range n, (U - d) * readFineAt s w idxBase (U - d) win,
       sW + ∑ d ∈ range n, readFineAt s w idxBase (U - d) win) := by
    intro n; induction n with
    | zero => intro sXW sW _; simp [scalarOddMCur.go]
    | succ m ih =>
      intro sXW sW hm
      unfold scalarOddMCur.go; dsimp only
      have hblt : Nat.blt (U - m) idxBase = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; omega
      have hpos_eq : Nat.sub U m = U - m := rfl
      have hv : (if Nat.beq (Nat.land (Nat.sub U m) (Nat.sub s 1)) 0 then
            let rel := Nat.sub (Nat.sub U m) idxBase
            let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
            getLaneW w c win else 0) = readFineAt s w idxBase (U - m) win := by
        unfold readFineAt; dsimp only; rw [hpos_eq, hblt]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hv, ih _ _ (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      ext <;> dsimp only <;> simp only [hadd_n, hmul_n, hsub_n] <;> ring
  rw [hgo 6 0 0 (le_refl _)]
  dsimp only
  simp only [zero_add, hshr, hshl, hsub_n, hmul_n]
  norm_num only
  rw [mul_comm _ 65536]

theorem evenStep_lane_lt92 (U0 cNum shFinal k : ℕ) (rf : ℕ → ℕ)
    (hU0_hi : U0 + 65536 ≤ 137390000) (hc : cNum ≤ 2 ^ shFinal) (hk : k ≤ 8) (_hsh : shFinal ≤ 38) (hrf : ∀ p, rf p < 2 ^ 36)
    (v : ℕ) (hv : v < 65536) :
    (cNum * (((65536 - 2049 * k) * ((65536 * (∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d)) + 2049 * k * (∑ d ∈ range 6, rf (U0 + v - d)) + 65535) / 65536) +
      2049 * k * ((65536 * (∑ d ∈ range 6, (U0 + v + 1 - d) * rf (U0 + v + 1 - d)) + 2049 * k * (∑ d ∈ range 6, rf (U0 + v + 1 - d)) + 65535) / 65536) + 65535) / 65536) + (2 ^ shFinal - 1)) / 2 ^ shFinal < 2 ^ 92 := by
  have h1 : ∀ V ≤ 137390000, ∑ d ∈ range 6, (V - d) * rf (V - d) ≤ 6 * 137390000 * 2 ^ 36 := fun V hV => by
    calc _ ≤ ∑ _d ∈ range 6, (137390000 * 2 ^ 36) := Finset.sum_le_sum fun d _ =>
            Nat.mul_le_mul (by omega) (le_of_lt (hrf (V - d)))
      _ = _ := by simp
  have h2 : ∀ V, ∑ d ∈ range 6, rf (V - d) ≤ 6 * 2 ^ 36 := fun V => by
    calc _ ≤ ∑ _d ∈ range 6, 2 ^ 36 := Finset.sum_le_sum fun d _ => (hrf _).le
      _ = _ := by simp
  have hdk : 2049 * k ≤ 65536 := by omega
  have hbound : ∀ V ≤ 137390000,
      (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) / 65536 ≤ 7 * 137390000 * 2 ^ 36 := fun V hV => by
    have ha := h1 V hV; have hb := h2 V
    have hle : 65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535 ≤ 65536 * (7 * 137390000 * 2 ^ 36) := by
      calc 65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535
          ≤ 65536 * (6 * 137390000 * 2 ^ 36) + 65536 * (6 * 2 ^ 36) + 65535 :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul hdk hb)) (le_refl _)
        _ ≤ 65536 * (7 * 137390000 * 2 ^ 36) := by omega
    exact (Nat.div_le_div_right hle).trans (by rw [Nat.mul_div_right _ (by norm_num)])
  set y1 := (65536 * (∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d)) + 2049 * k * (∑ d ∈ range 6, rf (U0 + v - d)) + 65535) / 65536
  set y2 := (65536 * (∑ d ∈ range 6, (U0 + v + 1 - d) * rf (U0 + v + 1 - d)) + 2049 * k * (∑ d ∈ range 6, rf (U0 + v + 1 - d)) + 65535) / 65536
  have hm1 : y1 ≤ 7 * 137390000 * 2 ^ 36 := hbound (U0 + v) (by omega)
  have hm2 : y2 ≤ 7 * 137390000 * 2 ^ 36 := hbound (U0 + v + 1) (by omega)
  have hbl : ((65536 - 2049 * k) * y1 + 2049 * k * y2 + 65535) / 65536 ≤ 8 * 137390000 * 2 ^ 36 := by
    have hle : (65536 - 2049 * k) * y1 + 2049 * k * y2 + 65535 ≤ 65536 * (8 * 137390000 * 2 ^ 36) := by
      calc (65536 - 2049 * k) * y1 + 2049 * k * y2 + 65535
          ≤ ((65536 - 2049 * k) * (7 * 137390000 * 2 ^ 36) + 2049 * k * (7 * 137390000 * 2 ^ 36)) + 65535 :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hm1) (Nat.mul_le_mul_left _ hm2)) (le_refl _)
        _ = ((65536 - 2049 * k) + 2049 * k) * (7 * 137390000 * 2 ^ 36) + 65535 := by ring
        _ = 65536 * (7 * 137390000 * 2 ^ 36) + 65535 := by rw [Nat.sub_add_cancel hdk]
        _ ≤ 65536 * (8 * 137390000 * 2 ^ 36) := by omega
    exact (Nat.div_le_div_right hle).trans (by rw [Nat.mul_div_right _ (by norm_num)])
  have hnum := Nat.add_le_add (Nat.mul_le_mul hc hbl) (le_refl (2 ^ shFinal - 1))
  have hdiv := Nat.div_le_div_right hnum (c := 2 ^ shFinal)
  have hq : (2 ^ shFinal * (8 * 137390000 * 2 ^ 36) + (2 ^ shFinal - 1)) / 2 ^ shFinal = 8 * 137390000 * 2 ^ 36 := by
    rw [mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos shFinal),
      Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos shFinal) zero_lt_one), zero_add]
  rw [hq] at hdiv
  exact hdiv.trans_lt (by norm_num)

end TelePrepA
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem word_sum3_sound (a b c : ℕ) (fa fb fc : ℕ → ℕ)
    (ha : a = word (2 ^ 96) 65536 fa) (hb : b = word (2 ^ 96) 65536 fb) (hc : c = word (2 ^ 96) 65536 fc)
    (hfa : ∀ i < 65536, fa i < 2 ^ 92) (hfb : ∀ i < 65536, fb i < 2 ^ 92) (hfc : ∀ i < 65536, fc i < 2 ^ 92)
    (u : ℕ) (hu : u < 65536) :
    ((lane 96 u ((a + b) + c) : ℕ) : ℝ) = ((lane 96 u a : ℕ) : ℝ) + ((lane 96 u b : ℕ) : ℝ) + ((lane 96 u c : ℕ) : ℝ) ∧
    ∃ fO : ℕ → ℕ, Nat.add (Nat.add a b) c = word (2 ^ 96) 65536 fO ∧ ∀ i < 65536, fO i < 3 * 2 ^ 92 := by
  have hlt123 : ∀ i < 65536, fa i + fb i + fc i < 2 ^ 96 := fun i hi => by
    have := hfa i hi; have := hfb i hi; have := hfc i hi; omega
  have habc : Nat.add (Nat.add a b) c = word (2 ^ 96) 65536 (fun i => fa i + fb i + fc i) := by
    change (a + b) + c = _; rw [ha, hb, word_add, hc, word_add]
  constructor
  · have hla : lane 96 u a = fa u := by rw [ha]; exact lane_word 96 65536 fa (fun i hi => (hfa i hi).trans (by norm_num)) hu
    have hlb : lane 96 u b = fb u := by rw [hb]; exact lane_word 96 65536 fb (fun i hi => (hfb i hi).trans (by norm_num)) hu
    have hlc : lane 96 u c = fc u := by rw [hc]; exact lane_word 96 65536 fc (fun i hi => (hfc i hi).trans (by norm_num)) hu
    have hls : lane 96 u ((a + b) + c) = fa u + fb u + fc u := by
      change lane 96 u (Nat.add (Nat.add a b) c) = _; rw [habc]; exact lane_word 96 65536 _ hlt123 hu
    rw [hls, hla, hlb, hlc]; push_cast; ring
  · exact ⟨fun i => fa i + fb i + fc i, habc, fun i hi => by
      dsimp only; have := hfa i hi; have := hfb i hi; have := hfc i hi; omega⟩

theorem word_sum4_sound (a b c d : ℕ) (fa fb fc fd : ℕ → ℕ)
    (ha : a = word (2 ^ 96) 65536 fa) (hb : b = word (2 ^ 96) 65536 fb)
    (hc : c = word (2 ^ 96) 65536 fc) (hd : d = word (2 ^ 96) 65536 fd)
    (hfa : ∀ i < 65536, fa i < 2 ^ 92) (hfb : ∀ i < 65536, fb i < 2 ^ 92)
    (hfc : ∀ i < 65536, fc i < 2 ^ 92) (hfd : ∀ i < 65536, fd i < 2 ^ 92) (u : ℕ) (hu : u < 65536) :
    ((lane 96 u (((a + b) + c) + d) : ℕ) : ℝ) =
      ((lane 96 u a : ℕ) : ℝ) + ((lane 96 u b : ℕ) : ℝ) + ((lane 96 u c : ℕ) : ℝ) + ((lane 96 u d : ℕ) : ℝ) ∧
    ∃ fE : ℕ → ℕ, Nat.add (Nat.add (Nat.add a b) c) d = word (2 ^ 96) 65536 fE ∧ ∀ i < 65536, fE i < 4 * 2 ^ 92 := by
  have hs3 := word_sum3_sound a b c fa fb fc ha hb hc hfa hfb hfc u hu
  have hlt1234 : ∀ i < 65536, fa i + fb i + fc i + fd i < 2 ^ 96 := fun i hi => by
    have := hfa i hi; have := hfb i hi; have := hfc i hi; have := hfd i hi; omega
  have habcd : Nat.add (Nat.add (Nat.add a b) c) d = word (2 ^ 96) 65536 (fun i => fa i + fb i + fc i + fd i) := by
    change ((a + b) + c) + d = _; rw [ha, hb, word_add, hc, word_add, hd, word_add]
  constructor
  · have hld : lane 96 u d = fd u := by rw [hd]; exact lane_word 96 65536 fd (fun i hi => (hfd i hi).trans (by norm_num)) hu
    have h123 : Nat.add (Nat.add a b) c = word (2 ^ 96) 65536 (fun i => fa i + fb i + fc i) := by
      change (a + b) + c = _; rw [ha, hb, word_add, hc, word_add]
    have h123l : lane 96 u ((a + b) + c) = fa u + fb u + fc u := by
      change lane 96 u (Nat.add (Nat.add a b) c) = _; rw [h123]; exact lane_word 96 65536 _ (fun i hi => by have := hlt1234 i hi; omega) hu
    have hls : lane 96 u (((a + b) + c) + d) = fa u + fb u + fc u + fd u := by
      change lane 96 u (Nat.add (Nat.add (Nat.add a b) c) d) = _; rw [habcd]; exact lane_word 96 65536 _ hlt1234 hu
    have hls3 : ((lane 96 u ((a + b) + c) : ℕ) : ℝ) = ((lane 96 u a : ℕ) : ℝ) + ((lane 96 u b : ℕ) : ℝ) + ((lane 96 u c : ℕ) : ℝ) := hs3.1
    rw [hls3.symm, hls, h123l, hld]; push_cast; ring
  · exact ⟨fun i => fa i + fb i + fc i + fd i, habcd, fun i hi => by
      dsimp only; have := hfa i hi; have := hfb i hi; have := hfc i hi; have := hfd i hi; omega⟩

end TeleStepA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def prev5FineFast (w idx0 U0 win : ℕ) : ℕ × ℕ :=
  let sub := sliceWin w (Nat.sub idx0 5) 5 win
  let v0 := getLaneW w 0 sub
  let v1 := getLaneW w 1 sub
  let v2 := getLaneW w 2 sub
  let v3 := getLaneW w 3 sub
  let v4 := getLaneW w 4 sub
  let pW := pack5_96 v0 v1 v2 v3 v4
  let pXW := pack5_96
    (Nat.mul (Nat.sub U0 5) v0) (Nat.mul (Nat.sub U0 4) v1)
    (Nat.mul (Nat.sub U0 3) v2) (Nat.mul (Nat.sub U0 2) v3) (Nat.mul (Nat.sub U0 1) v4)
  (pW, pXW)

def prev5S2Fast (c0 U0 win : ℕ) : ℕ × ℕ :=
  let sub := sliceWin 36 (Nat.sub c0 2) 2 win
  let v4 := getLaneW 36 0 sub
  let v2 := getLaneW 36 1 sub
  let pW := pack5_96 0 v4 0 v2 0
  let pXW := pack5_96 0 (Nat.mul (Nat.sub U0 4) v4) 0 (Nat.mul (Nat.sub U0 2) v2) 0
  (pW, pXW)

def buildDeltaPrevsFast (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ) : S2BlkPrevs :=
  let r0 := Nat.mul 65536 b
  let U0 := Nat.add jMin r0
  let idx1 := Nat.add r0 48
  let c2 := Nat.add (Nat.shiftRight r0 1) 24
  let c4 := Nat.add (Nat.shiftRight r0 2) 12
  { p2 := prev5FineFast 32 idx1 U0 b1.w2
    p3 := prev5FineFast 36 idx1 U0 b1.w3
    p4 := prev5S2Fast c2 U0 b2.w4
    p5 := prev5S2Fast c2 U0 b2.w5
    p6 := prev5S4 36 c4 U0 b4.w6
    p7 := prev5S4 32 c4 U0 b4.w7
    p8 := if Nat.ble 136052740 U0 then
        prev5S4 32 (Nat.shiftRight (Nat.sub U0 136052736) 2) U0 b4.w8
      else (0, 0) }

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem shiftRight_mono {a b k : ℕ} (h : a ≤ b) :
    Nat.shiftRight a k ≤ Nat.shiftRight b k := by
  change a >>> k ≤ b >>> k
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right h

theorem posToC_le (s idxBase a b : ℕ) (hab : a ≤ b) (_hb : idxBase ≤ b) :
    posToC s idxBase a ≤
      (let rel := Nat.sub b idxBase
       if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2) := by
  unfold posToC
  by_cases ha : Nat.ble a idxBase = true
  · rw [ite_eq_left ha]; exact Nat.zero_le _
  · rw [ite_eq_right ha]
    have hrel : Nat.sub a idxBase ≤ Nat.sub b idxBase := Nat.sub_le_sub_right hab idxBase
    split_ifs
    · exact hrel
    · exact shiftRight_mono hrel
    · exact shiftRight_mono hrel

theorem le_posToC (s idxBase a b : ℕ) (hab : a ≤ b) (ha : idxBase ≤ a) :
    (let rel := Nat.sub a idxBase
     if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2) ≤
      posToC s idxBase b := by
  unfold posToC
  by_cases hb : Nat.ble b idxBase = true
  · have hbe : b ≤ idxBase := Nat.le_of_ble_eq_true hb
    have hae : a = idxBase := Nat.le_antisymm (Nat.le_trans hab hbe) ha
    rw [ite_eq_left hb, hae, nsub_eq, Nat.sub_self]
    split_ifs <;> exact Nat.zero_le _
  · rw [ite_eq_right hb]
    have hrel : Nat.sub a idxBase ≤ Nat.sub b idxBase := Nat.sub_le_sub_right hab idxBase
    split_ifs
    · exact hrel
    · exact shiftRight_mono hrel
    · exact shiftRight_mono hrel

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem sliceOne12Fast_eq (chunk startInChunk nBins : ℕ) :
    sliceOne12Fast (onesMask (Nat.mul 12 1048576)) chunk startInChunk nBins =
      sliceOne12 chunk startInChunk nBins := by
  unfold sliceOne12Fast sliceOne12
  split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl

theorem sliceFine12Param_eq (startBin nBins : ℕ) :
    sliceFine12Param (onesMask (Nat.mul 12 1048576))
      T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
      startBin nBins = sliceFine12 startBin nBins := by
  unfold sliceFine12Param sliceFine12
  simp only [sliceOne12Fast_eq]

theorem sliceOne12_lt (chunk startInChunk nBins : ℕ) :
    sliceOne12 chunk startInChunk nBins < 2 ^ (12 * nBins) := by
  unfold sliceOne12
  change (chunk >>> (12 * startInChunk)) &&& onesMask (12 * nBins) < 2 ^ (12 * nBins)
  rw [onesMask_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lor_slice12_lt (a b loN nBins : ℕ) (hlo : loN ≤ nBins)
    (ha : a < 2 ^ (12 * loN)) (hb : b < 2 ^ (12 * (nBins - loN))) :
    Nat.lor a (Nat.shiftLeft b (Nat.mul 12 loN)) < 2 ^ (12 * nBins) := by
  change a ||| (b <<< (12 * loN)) < 2 ^ (12 * nBins)
  have h1 : a < 2 ^ (12 * nBins) :=
    ha.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 12 hlo))
  have hsum : 12 * (nBins - loN) + 12 * loN = 12 * nBins := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hlo]
  have h2 : b <<< (12 * loN) < 2 ^ (12 * nBins) := by
    rw [Nat.shiftLeft_eq]
    have hmul := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos (12 * loN))
    rwa [← pow_add, hsum] at hmul
  exact Nat.or_lt_two_pow h1 h2

theorem sub_le_of_not_ble (L s n : ℕ) (h : ¬ (Nat.ble (Nat.add s n) L = true)) :
    L - s ≤ n := by
  have hgt : L < s + n := Nat.lt_of_not_le (fun hle => h (Nat.ble_eq_true_of_le hle))
  have hle : L ≤ n + s := Nat.add_comm s n ▸ Nat.le_of_lt hgt
  exact Nat.sub_le_of_le_add hle

theorem sliceFine12Param_lt (c0 c1 c2 startBin nBins : ℕ) :
    sliceFine12Param (onesMask (Nat.mul 12 1048576)) c0 c1 c2 startBin nBins <
      2 ^ (12 * nBins) := by
  unfold sliceFine12Param
  simp only [sliceOne12Fast_eq]
  split_ifs with h1 h2 h3 h4 h5
  · exact sliceOne12_lt c0 startBin nBins
  · have hlo : L1 - startBin ≤ nBins := sub_le_of_not_ble L1 startBin nBins h2
    exact lor_slice12_lt _ _ _ nBins hlo
      (sliceOne12_lt c0 startBin (L1 - startBin))
      (sliceOne12_lt c1 0 (nBins - (L1 - startBin)))
  · exact sliceOne12_lt c1 (startBin - L1) nBins
  · have hlo : L1 - (startBin - L1) ≤ nBins := sub_le_of_not_ble L1 (startBin - L1) nBins h4
    exact lor_slice12_lt _ _ _ nBins hlo
      (sliceOne12_lt c1 (startBin - L1) (L1 - (startBin - L1)))
      (sliceOne12_lt c2 0 (nBins - (L1 - (startBin - L1))))
  · exact sliceOne12_lt c2 (startBin - (L1 + L1)) nBins
  · exact Nat.two_pow_pos _

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem word_lane_of_lt (w n x : ℕ) (hx : x < 2 ^ (w * n)) :
    HatBase.word (2 ^ w) n (fun i => HatBase.lane w i x) = x := by
  cases w with
  | zero =>
    have hx0 : x = 0 := by
      rw [Nat.zero_mul, pow_zero] at hx
      exact Nat.lt_one_iff.mp hx
    subst hx0
    have hl0 : ∀ i < n, HatBase.lane 0 i 0 = 0 := fun i _ => by
      simp only [HatBase.lane, pow_zero, Nat.mod_one]
    exact HatBase.word_zero 1 n hl0
  | succ w' =>
    have hw : 0 < w' + 1 := Nat.succ_pos w'
    have hlv : ∀ i < n, HatBase.lane (w' + 1) i x < 2 ^ (w' + 1) := fun i _ =>
      Nat.mod_lt _ (Nat.two_pow_pos _)
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < (w' + 1) * n
    · let i := p / (w' + 1)
      let j := p % (w' + 1)
      have hi : i < n := Nat.div_lt_of_lt_mul (mul_comm (w' + 1) n ▸ hp)
      have hj : j < w' + 1 := Nat.mod_lt p hw
      have hp_eq : p = (w' + 1) * i + j := (Nat.div_add_mod p (w' + 1)).symm
      rw [hp_eq, HatBase.bit_word hlv hi hj, HatBase.lane,
        Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_comm]
    · have hbig : 2 ^ ((w' + 1) * n) ≤ 2 ^ p :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hp)
      rw [Nat.testBit_lt_two_pow ((HatBase.word_lt (w' + 1) n _ hlv).trans_le hbig),
        Nat.testBit_lt_two_pow (hx.trans_le hbig)]

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def packWin16TreeAux (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) :
    ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _ => (true, 0)
  | _ + 1, 0, _ => (true, 0)
  | _ + 1, 1, x => f x
  | fuel + 1, n, x =>
    let mid := Nat.shiftRight n 1
    let spIn := Nat.mul mid blkSrcBits
    let lo := packWin16TreeAux blkSrcBits blkDstBits f fuel mid (Nat.land x (onesMask spIn))
    let hi := packWin16TreeAux blkSrcBits blkDstBits f fuel (Nat.sub n mid) (Nat.shiftRight x spIn)
    (lo.1 && hi.1, Nat.lor lo.2 (Nat.shiftLeft hi.2 (Nat.mul mid blkDstBits)))

def packWin16Tree (wSrc wDst pShift : ℕ) (isCeil : Bool) (nLanes X : ℕ) : Bool × ℕ :=
  let nBlks := Nat.shiftRight (Nat.add nLanes 65535) 16
  let ms := T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0
  let addM :=
    if Nat.beq pShift 0 then 0
    else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1)
  let maskLo := T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1)
  let maskHi := T784G4.Stage2.FusionBridge.rep2T wSrc 16
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst)
  let topM := T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1))
  let blkSrcBits := Nat.mul wSrc 65536
  let blkDstBits := Nat.mul wDst 65536
  let maskSrc := onesMask blkSrcBits
  let f := fun slice => packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM (Nat.land slice maskSrc)
  let res := packWin16TreeAux blkSrcBits blkDstBits f 10 nBlks X
  (res.1, Nat.land res.2 (onesMask (Nat.mul wDst nLanes)))

theorem packWin16TreeAux_one (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) (fuel x : ℕ) :
    packWin16TreeAux blkSrcBits blkDstBits f (fuel + 1) 1 x = f x := rfl

theorem packWin16TreeAux_step (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) (fuel m' x : ℕ) :
    packWin16TreeAux blkSrcBits blkDstBits f (fuel + 1) (m' + 2) x =
      let mid := Nat.shiftRight (m' + 2) 1
      let spIn := Nat.mul mid blkSrcBits
      let lo := packWin16TreeAux blkSrcBits blkDstBits f fuel mid (Nat.land x (onesMask spIn))
      let hi := packWin16TreeAux blkSrcBits blkDstBits f fuel (Nat.sub (m' + 2) mid) (Nat.shiftRight x spIn)
      (lo.1 && hi.1, Nat.lor lo.2 (Nat.shiftLeft hi.2 (Nat.mul mid blkDstBits))) := rfl

theorem compWidthId (w d : ℕ) (hw : 0 < w) (x : ℕ) (hx : x < 2 ^ (w * 2 ^ d)) :
    MulCert.compactM w w d (MulCert.mkMasks w w d 0) x = x := by
  have h := MulCert.compactM_word w w d hw (le_refl w) (fun i => HatBase.lane w i x)
    (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos w))
  have hw_eq : MulCert.word (2 ^ w) (2 ^ d) (fun i => HatBase.lane w i x) = x :=
    word_lane_of_lt w (2 ^ d) x hx
  rwa [hw_eq] at h

end BandFastA7
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_b3Fast (cm400 : S2CertMask) (pc : S2B1P2Core)
    (h0 h1 h2_1 h3 h3_4 h3_5 pre3 w3 : ℕ) : ℕ :=
  let p1_0 := pqWordWH 36 cm400 h0
  let p1_1 := pqWordWH 36 cm400 h1
  let p1_2 := pqWordWH 36 cm400 h2_1
  let p1_3 := pqWordWH 36 cm400 h3
  let b3_pq :=
    Nat.add (pqPair3 0 pc.p0 p1_0)
      (Nat.add (pqPair3 1 pc.p0 p1_1)
        (Nat.add (pqPair3 2 pc.p0 p1_2)
          (Nat.add (pqPair3 3 pc.p0 p1_3)
            (Nat.add (pqPair3 1 pc.p1 p1_0)
              (Nat.add (pqPair3 2 pc.p1 p1_1)
                (Nat.add (pqPair3 3 pc.p1 p1_2)
                  (Nat.add (pqPair3 2 pc.p2 p1_0)
                    (Nat.add (pqPair3 3 pc.p2 p1_1) (pqPair3 3 pc.p3 p1_0)))))))))
  let p3_4 := pqWordWH 36 cm400 h3_4
  let p3_5 := pqWordW 36 pre3 (Nat.land h3_5 (onesMask (Nat.mul 36 pre3)))
  Nat.add
    (Nat.add b3_pq
      (Nat.add (pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul 4 L1h)) p3_4.1 p3_4.2 false)
        (pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul 5 L1h)) p3_5.1 p3_5.2 false)))
    (baseRamp48 3 280 1 36 0 12 false (Nat.land w3 (onesMask (Nat.mul 36 49))))

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section WaveExec
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem list_getD_append_lt (xs ys : List ℕ) (j d : ℕ) (hj : j < xs.length) :
    (xs ++ ys).getD j d = xs.getD j d := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hj)

theorem list_getD_append_ge (xs ys : List ℕ) (j d : ℕ) (hj : xs.length ≤ j) :
    (xs ++ ys).getD j d = ys.getD (j - xs.length) d := by
  induction xs generalizing j with
  | nil => simp
  | cons a as ih =>
    cases j with
    | zero => simp at hj
    | succ k =>
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub] at hj ⊢
      exact ih k (Nat.le_of_succ_le_succ hj)

theorem blkListSpec_append_fn (f : ℕ → Bool × ℕ) (off n m : ℕ) (xs ys : List ℕ)
    (hx_len : xs.length = n) (hx_get : ∀ j < n, xs.getD j 0 = (f (off + j)).2)
    (hx_ok : ∀ j < n, (f (off + j)).1 = true)
    (hy_len : ys.length = m) (hy_get : ∀ j < m, ys.getD j 0 = (f (off + n + j)).2)
    (hy_ok : ∀ j < m, (f (off + n + j)).1 = true) :
    (xs ++ ys).length = n + m ∧
    (∀ j < n + m, (xs ++ ys).getD j 0 = (f (off + j)).2) ∧
    (∀ j < n + m, (f (off + j)).1 = true) := by
  refine ⟨by rw [List.length_append, hx_len, hy_len], fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hjn : j < n
    · rw [list_getD_append_lt xs ys j 0 (by rw [hx_len]; exact hjn), hx_get j hjn]
    · have hge : xs.length ≤ j := by rw [hx_len]; exact Nat.le_of_not_lt hjn
      have hjn' : j - n < m := by omega
      have hidx : off + n + (j - n) = off + j := by omega
      rw [list_getD_append_ge xs ys j 0 hge, hx_len, hy_get (j - n) hjn', hidx]
  · by_cases hjn : j < n
    · exact hx_ok j hjn
    · have hjn' : j - n < m := by omega
      have hidx : off + n + (j - n) = off + j := by omega
      rw [← hidx]; exact hy_ok (j - n) hjn'

end WaveExec
end T784G4.Stage2

end
