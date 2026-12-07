import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M19Stage2Base

noncomputable section

namespace T784G4.Stage2
section MulCertExt
open Finset T784G4.Const
open T784G4.Stage2.MulCert
theorem pqChunk4_sound (w L4 : ℕ) (hw : 0 < w)
    (hL4 : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1)
    (f : ℕ → ℕ) (hf : ∀ k < 4 * L4, f k < 2 ^ w)
    (X : ℕ) (hX : X = MulCert.word (2 ^ w) (4 * L4) f) :
    pqChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) X =
      (∑ i ∈ range (4 * L4), f i, ∑ i ∈ range (4 * L4), i * f i) := by
  have hw4 : 0 < 4 * w := by omega
  have hwle : w ≤ 4 * w := by omega
  let g (r j : ℕ) : ℕ := if j < L4 then f (4 * j + r) else 0
  have hg_lt (r : ℕ) (hr : r < 4) (j : ℕ) : g r j < 2 ^ w := by
    dsimp [g]
    split_ifs with hj
    · exact hf (4 * j + r) (by omega)
    · exact Nat.two_pow_pos w
  have hg_lt4 (r : ℕ) (hr : r < 4) (j : ℕ) : g r j < 2 ^ (4 * w) :=
    (hg_lt r hr j).trans_le (Nat.pow_le_pow_right (by norm_num) hwle)
  have hmask_lt : (1 <<< w) - 1 < 2 ^ (4 * w) := by
    rw [Nat.one_shiftLeft]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by norm_num) hwle
    omega
  have hxr (r : ℕ) (hr : r < 4) :
      (X >>> (w * r)) &&& rep (4 * w) L4 ((1 <<< w) - 1) = MulCert.word (2 ^ (4 * w)) L4 (g r) := by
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
        bit_word (fun k _ => hg_lt4 r hr k) hj hb,
        Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hbw : b < w
      · simp only [hbw, decide_true, Bool.and_true]
        rw [hX, show w * r + (4 * w * j + b) = w * (4 * j + r) + b by ring]
        rw [bit_word hf (by omega : 4 * j + r < 4 * L4) hbw]
        simp [g, hj]
      · simp only [hbw, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hg_lt r hr j).trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
    · have hbig : 2 ^ (4 * w * L4) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hrep_lt : rep (4 * w) L4 ((1 <<< w) - 1) < 2 ^ (4 * w * L4) := by
        rw [rep_eq (4 * w) L4 _ hw4]
        exact word_lt (4 * w) L4 _ (fun _ _ => hmask_lt)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (hrep_lt.trans_le hbig), Bool.and_false,
        Nat.testBit_lt_two_pow ((word_lt (4 * w) L4 _ (fun k _ => hg_lt4 r hr k)).trans_le hbig)]
  have hrec (r : ℕ) (hr : r < 4) :
      ((X >>> (w * r)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) =
        ∑ j ∈ range L4, f (4 * j + r) ∧
      ((X >>> (w * r)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) / ((1 <<< (4 * w)) - 1) % ((1 <<< (4 * w)) - 1) =
        ∑ j ∈ range L4, j * f (4 * j + r) := by
    rw [hxr r hr]
    have htot : total (g r) L4 < 2 ^ (4 * w) - 1 := by
      unfold total
      calc
        ∑ j ∈ range L4, g r j ≤ ∑ _j ∈ range L4, 2 ^ w := Finset.sum_le_sum (fun j _ => (hg_lt r hr j).le)
        _ = L4 * 2 ^ w := by simp
        _ ≤ L4 * L4 * 2 ^ w := by
          by_cases h0 : L4 = 0
          · simp [h0]
          · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right L4 (Nat.pos_of_ne_zero h0))
        _ < 2 ^ (4 * w) - 1 := hL4
    have hmom : moment (g r) L4 < 2 ^ (4 * w) - 1 := by
      unfold moment
      calc
        ∑ j ∈ range L4, j * g r j ≤ ∑ _j ∈ range L4, L4 * 2 ^ w := Finset.sum_le_sum (fun j hj =>
          Nat.mul_le_mul (mem_range.mp hj).le (hg_lt r hr j).le)
        _ = L4 * L4 * 2 ^ w := by simp [mul_assoc]
        _ < 2 ^ (4 * w) - 1 := hL4
    have hsh := recover_shift (4 * w) L4 (g r) htot hmom
    have hcongr1 : total (g r) L4 = ∑ j ∈ range L4, f (4 * j + r) :=
      Finset.sum_congr rfl fun j hj => by simp [g, mem_range.mp hj]
    have hcongr2 : moment (g r) L4 = ∑ j ∈ range L4, j * f (4 * j + r) :=
      Finset.sum_congr rfl fun j hj => by simp [g, mem_range.mp hj]
    exact ⟨hsh.1.trans hcongr1, hsh.2.trans hcongr2⟩
  have hpartP : ∀ n : ℕ, ∑ i ∈ range (4 * n), f i =
      (∑ j ∈ range n, f (4 * j)) + (∑ j ∈ range n, f (4 * j + 1)) +
      (∑ j ∈ range n, f (4 * j + 2)) + (∑ j ∈ range n, f (4 * j + 3)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 4 * (n + 1) = 4 * n + 4 by ring, Finset.sum_range_add, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      ring
  have hpartQ : ∀ n : ℕ, ∑ i ∈ range (4 * n), i * f i =
      4 * ((∑ j ∈ range n, j * f (4 * j)) + (∑ j ∈ range n, j * f (4 * j + 1)) +
           (∑ j ∈ range n, j * f (4 * j + 2)) + (∑ j ∈ range n, j * f (4 * j + 3))) +
      ((∑ j ∈ range n, f (4 * j + 1)) + 2 * (∑ j ∈ range n, f (4 * j + 2)) +
       3 * (∑ j ∈ range n, f (4 * j + 3))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 4 * (n + 1) = 4 * n + 4 by ring, Finset.sum_range_add, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      ring
  have hr0 := hrec 0 (by norm_num)
  have hr1 := hrec 1 (by norm_num)
  have hr2 := hrec 2 (by norm_num)
  have hr3 := hrec 3 (by norm_num)
  unfold pqChunk4 pqStride4
  dsimp only
  apply Prod.ext
  · change (X &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) +
      ((X >>> w) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) +
      ((X >>> (w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) +
      ((X >>> (w + w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) = _
    rw [show X &&& rep (4 * w) L4 ((1 <<< w) - 1) = (X >>> (w * 0)) &&& rep (4 * w) L4 ((1 <<< w) - 1) by simp,
      show X >>> w = X >>> (w * 1) by simp,
      show X >>> (w + w) = X >>> (w * 2) by rw [show w + w = w * 2 by ring],
      show X >>> (w + w + w) = X >>> (w * 3) by rw [show w + w + w = w * 3 by ring],
      hr0.1, hr1.1, hr2.1, hr3.1, hpartP L4]
    simp only [Nat.add_zero]
  · change (((X &&& rep (4 * w) L4 ((1 <<< w) - 1)) / ((1 <<< (4 * w)) - 1) % ((1 <<< (4 * w)) - 1) +
      ((X >>> w) &&& rep (4 * w) L4 ((1 <<< w) - 1)) / ((1 <<< (4 * w)) - 1) % ((1 <<< (4 * w)) - 1) +
      ((X >>> (w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) / ((1 <<< (4 * w)) - 1) % ((1 <<< (4 * w)) - 1) +
      ((X >>> (w + w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) / ((1 <<< (4 * w)) - 1) % ((1 <<< (4 * w)) - 1)) <<< 2) +
      (((X >>> w) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1) +
      (((((X >>> (w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1)) <<< 1) +
      3 * (((X >>> (w + w + w)) &&& rep (4 * w) L4 ((1 <<< w) - 1)) % ((1 <<< (4 * w)) - 1)))) = _
    rw [show X &&& rep (4 * w) L4 ((1 <<< w) - 1) = (X >>> (w * 0)) &&& rep (4 * w) L4 ((1 <<< w) - 1) by simp,
      show X >>> w = X >>> (w * 1) by simp,
      show X >>> (w + w) = X >>> (w * 2) by rw [show w + w = w * 2 by ring],
      show X >>> (w + w + w) = X >>> (w * 3) by rw [show w + w + w = w * 3 by ring],
      hr0.2, hr1.2, hr2.2, hr3.2, hr1.1, hr2.1, hr3.1, hpartQ L4,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp only [Nat.add_zero]
    ring

theorem addCert4_sound (w L4 : ℕ) (hw : 0 < w)
    (hL4 : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ k < 4 * L4, fa k < 2 ^ w)
    (hfb : ∀ k < 4 * L4, fb k < 2 ^ w)
    (A B dA dB : ℕ)
    (hA : A = MulCert.word (2 ^ w) (4 * L4) fa)
    (hB : B = MulCert.word (2 ^ w) (4 * L4) fb)
    (hdA : dA = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) A)
    (hdB : dB = dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) B)
    (hhi : (A + B) >>> (4 * w * L4) = 0)
    (hok : dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) (A + B) = dA + dB) :
    (∀ k < 4 * L4, fa k + fb k < 2 ^ w) ∧
    A + B = MulCert.word (2 ^ w) (4 * L4) (fun k => fa k + fb k) ∧
    (∀ k < 4 * L4, lane w k (A + B) = fa k + fb k) := by
  have hw2 : 2 ≤ 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    simpa using this
  have h4w : w * (4 * L4) = 4 * w * L4 := by ring
  have hAlt : A < 2 ^ (4 * w * L4) := by rw [hA, ← h4w]; exact word_lt w (4 * L4) fa hfa
  have hBlt : B < 2 ^ (4 * w * L4) := by rw [hB, ← h4w]; exact word_lt w (4 * L4) fb hfb
  have hSlt : A + B < 2 ^ (4 * w * L4) := by
    rw [Nat.shiftRight_eq_div_pow] at hhi
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hhi
  have hAB : A + B = MulCert.word (2 ^ w) (4 * L4) (fun k => fa k + fb k) := by
    rw [hA, hB, word_add]
  have hdA_eq : dA = dsum0 (2 ^ w) (4 * L4) A := by
    rw [hdA, dsumChunk4_eq w L4 A hw hL4 hAlt]
  have hdB_eq : dB = dsum0 (2 ^ w) (4 * L4) B := by
    rw [hdB, dsumChunk4_eq w L4 B hw hL4 hBlt]
  have hds : dsum0 (2 ^ w) (4 * L4) (A + B) = ∑ k ∈ range (4 * L4), (fa k + fb k) := by
    rw [← dsumChunk4_eq w L4 (A + B) hw hL4 hSlt, hok, hdA_eq, hdB_eq,
      hA, hB, dsum0_word (2 ^ w) _ (Nat.two_pow_pos w) fa hfa,
      dsum0_word (2 ^ w) _ (Nat.two_pow_pos w) fb hfb, Finset.sum_add_distrib]
  have hAB_sum : A + B = ∑ k ∈ range (4 * L4), (fa k + fb k) * (2 ^ w) ^ k := hAB
  have hpoly := (dsum0_poly (2 ^ w) hw2 (4 * L4) 0 (fun k => fa k + fb k)).2
    (by rw [zero_add, ← hAB_sum, zero_add]; exact hds)
  have hlt : ∀ k < 4 * L4, fa k + fb k < 2 ^ w := by
    intro k hk
    have hd := (hpoly.2.2 k hk).2
    split_ifs at hd with hk0
    · subst hk0; simpa using hd
    · simpa using hd
  refine ⟨hlt, hAB, fun k hk => ?_⟩
  rw [hAB]
  exact lane_word w (4 * L4) (fun i => fa i + fb i) hlt hk

abbrev slideSum6_96 := T784G4.Stage2.FusionBridge.slidingSum6Word96
theorem lor_shiftLeft_eq_add_of_lt {a b k : ℕ} (ha : a < 2 ^ k) :
    Nat.lor a (Nat.shiftLeft b k) = a + 2 ^ k * b := by
  change a ||| (b <<< k) = a + 2 ^ k * b
  have hdisj : a + (b <<< k) = a ||| (b <<< k) := by
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < k
    · have hb : (b <<< k).testBit p = false := by
        rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
      have hmod : (a + 2 ^ k * b) % 2 ^ k = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have hadd : (a + (b <<< k)).testBit p = a.testBit p := by
        rw [Nat.shiftLeft_eq, mul_comm]
        have t1 := congrArg (fun z : ℕ => z.testBit p) hmod
        rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and] at t1
        exact t1
      rw [hadd, Nat.testBit_or, hb, Bool.or_false]
    · have hge : k ≤ p := by omega
      have ha0 : a.testBit p = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
      have hsh : a + (b <<< k) = a + 2 ^ k * b := by
        rw [Nat.shiftLeft_eq, mul_comm]
      have hdiv : (a + 2 ^ k * b) / 2 ^ k = b := by
        rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, add_zero]
      have hmul : (a + 2 ^ k * b).testBit p = (b <<< k).testBit p := by
        rw [Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and]
        have hp_eq : p = (p - k) + k := by omega
        conv_lhs => rw [hp_eq, ← Nat.testBit_div_two_pow, hdiv]
      rw [hsh, hmul, Nat.testBit_or, ha0, Bool.false_or]
  rw [← hdisj, Nat.shiftLeft_eq, mul_comm]

theorem expandChunkedAux_eq (S w d : ℕ) (hw : 0 < w) (hS : w ≤ S) :
    ∀ (nBlks off : ℕ) (f : ℕ → ℕ) (acc : ℕ),
      acc < 2 ^ (S * off) →
      (∀ i < nBlks * 2 ^ d, f i < 2 ^ w) →
      expandChunkedAux S w d (mkMasks S w d 0)
        ((1 <<< (w * 2 ^ d)) - 1) (w * 2 ^ d) (S * 2 ^ d)
        nBlks (MulCert.word (2 ^ w) (nBlks * 2 ^ d) f) (S * off) acc =
      acc + 2 ^ (S * off) * MulCert.word (2 ^ S) (nBlks * 2 ^ d) f := by
  intro nBlks
  induction nBlks with
  | zero =>
    intro off f acc _ _
    simp [expandChunkedAux, MulCert.word]
  | succ rem ih =>
    intro off f acc hacc hf
    have hsplitW : (rem + 1) * 2 ^ d = 2 ^ d + rem * 2 ^ d := by ring
    have hlo_lt : MulCert.word (2 ^ w) (2 ^ d) f < 2 ^ (w * 2 ^ d) :=
      word_lt w (2 ^ d) f (fun i hi => hf i (by omega))
    have hlo_ltS : MulCert.word (2 ^ S) (2 ^ d) f < 2 ^ (S * 2 ^ d) :=
      word_lt S (2 ^ d) f (fun i hi =>
        (hf i (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) hS))
    have hword_split := word_split (2 ^ w) (2 ^ d) (rem * 2 ^ d) f
    have hslice : Nat.land (MulCert.word (2 ^ w) ((rem + 1) * 2 ^ d) f) ((1 <<< (w * 2 ^ d)) - 1) =
        MulCert.word (2 ^ w) (2 ^ d) f := by
      change (MulCert.word (2 ^ w) ((rem + 1) * 2 ^ d) f) &&& ((1 <<< (w * 2 ^ d)) - 1) = _
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, hsplitW, hword_split, ← pow_mul,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    have hrem : Nat.shiftRight (MulCert.word (2 ^ w) ((rem + 1) * 2 ^ d) f) (w * 2 ^ d) =
        MulCert.word (2 ^ w) (rem * 2 ^ d) (fun j => f (2 ^ d + j)) := by
      change (MulCert.word (2 ^ w) ((rem + 1) * 2 ^ d) f) >>> (w * 2 ^ d) = _
      rw [Nat.shiftRight_eq_div_pow, hsplitW, hword_split, ← pow_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, zero_add]
    have hexp : expandM S w d (mkMasks S w d 0) (MulCert.word (2 ^ w) (2 ^ d) f) =
        MulCert.word (2 ^ S) (2 ^ d) f :=
      expandM_word S w d hw hS f (fun i hi => hf i (by omega))
    have hacc'_eq : Nat.lor acc (Nat.shiftLeft (MulCert.word (2 ^ S) (2 ^ d) f) (S * off)) =
        acc + 2 ^ (S * off) * MulCert.word (2 ^ S) (2 ^ d) f :=
      lor_shiftLeft_eq_add_of_lt hacc
    have hacc'_lt : acc + 2 ^ (S * off) * MulCert.word (2 ^ S) (2 ^ d) f < 2 ^ (S * (off + 2 ^ d)) := by
      rw [mul_add, pow_add]
      have h1 : MulCert.word (2 ^ S) (2 ^ d) f + 1 ≤ 2 ^ (S * 2 ^ d) := hlo_ltS
      calc acc + 2 ^ (S * off) * MulCert.word (2 ^ S) (2 ^ d) f
          < 2 ^ (S * off) + 2 ^ (S * off) * MulCert.word (2 ^ S) (2 ^ d) f := by omega
        _ = 2 ^ (S * off) * (MulCert.word (2 ^ S) (2 ^ d) f + 1) := by ring
        _ ≤ 2 ^ (S * off) * 2 ^ (S * 2 ^ d) := Nat.mul_le_mul_left _ h1
    have hsh : Nat.add (S * off) (S * 2 ^ d) = S * (off + 2 ^ d) := by
      change S * off + S * 2 ^ d = S * (off + 2 ^ d)
      ring
    unfold expandChunkedAux
    dsimp only
    rw [hslice, hexp, hacc'_eq, hrem, hsh]
    rw [ih (off + 2 ^ d) (fun j => f (2 ^ d + j)) _ hacc'_lt
      (fun j hj => hf (2 ^ d + j) (by omega))]
    rw [hsplitW, word_split (2 ^ S) (2 ^ d) (rem * 2 ^ d) f, ← pow_mul, mul_add, pow_add]
    ring

end MulCertExt
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
theorem repBinAux_eq (fuel : ℕ) :
    ∀ (n base k0 m0 cur acc unit : ℕ),
      0 < base →
      unit < 2 ^ base →
      cur = MulCert.word (2 ^ base) k0 (fun _ => unit) →
      acc = MulCert.word (2 ^ base) m0 (fun _ => unit) →
      n < 2 ^ fuel →
      repBinAux fuel n (base * k0) cur acc =
        MulCert.word (2 ^ base) (n * k0 + m0) (fun _ => unit) := by
  induction fuel with
  | zero =>
    intro n base k0 m0 cur acc unit _ _ _ hacc hn
    have hn0 : n = 0 := by omega
    subst hn0
    simpa [repBinAux] using hacc
  | succ f ih =>
    intro n base k0 m0 cur acc unit hbase hunit hcur hacc hn
    have hcur_lt : cur < 2 ^ (base * k0) := by
      rw [hcur]
      exact MulCert.word_lt base k0 (fun _ => unit) (fun _ _ => hunit)
    have hacc'_eq :
        (if Nat.beq (Nat.land n 1) 1 then Nat.lor (Nat.shiftLeft acc (base * k0)) cur else acc) =
        MulCert.word (2 ^ base) ((n % 2) * k0 + m0) (fun _ => unit) := by
      have hland : Nat.land n 1 = n % 2 := by
        change n &&& 1 = n % 2
        rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, pow_one]
      rw [hland]
      by_cases hodd : n % 2 = 1
      · rw [hodd, show Nat.beq 1 1 = true by rfl, ite_eq_left rfl, one_mul]
        have hlor : Nat.lor (Nat.shiftLeft acc (base * k0)) cur = cur + 2 ^ (base * k0) * acc := by
          have := lor_shiftLeft_eq_add_of_lt (a := cur) (b := acc) (k := base * k0) hcur_lt
          have hcomm : Nat.lor (Nat.shiftLeft acc (base * k0)) cur = Nat.lor cur (Nat.shiftLeft acc (base * k0)) :=
            Nat.or_comm _ _
          rw [hcomm, this]
        rw [hlor, hcur, hacc, MulCert.word_split (2 ^ base) k0 m0, ← pow_mul]
      · have heven : n % 2 = 0 := by omega
        rw [heven, show Nat.beq 0 1 = false by rfl, ite_eq_right Bool.false_ne_true, zero_mul, zero_add]
        exact hacc
    have hsh1 : Nat.shiftRight n 1 = n / 2 := by
      change n >>> 1 = n / 2; rw [Nat.shiftRight_eq_div_pow, pow_one]
    unfold repBinAux
    dsimp only
    rw [hacc'_eq, hsh1]
    by_cases hdiv0 : n / 2 = 0
    · rw [hdiv0, show Nat.beq 0 0 = true by rfl, ite_eq_left rfl]
      have hn_eq : n = n % 2 := by omega
      rw [← hn_eq]
    · have hbeq_f : Nat.beq (n / 2) 0 = false := by
        cases hq : Nat.beq (n / 2) 0
        · rfl
        · exfalso; exact hdiv0 (Nat.eq_of_beq_eq_true hq)
      rw [ite_eq_right (by rw [hbeq_f]; exact Bool.false_ne_true)]
      have h2step : Nat.shiftLeft (base * k0) 1 = base * (2 * k0) := by
        change (base * k0) <<< 1 = _; rw [Nat.shiftLeft_eq, pow_one]; ring
      have hcur2 : Nat.lor cur (Nat.shiftLeft cur (base * k0)) =
          MulCert.word (2 ^ base) (2 * k0) (fun _ => unit) := by
        rw [lor_shiftLeft_eq_add_of_lt hcur_lt, hcur, show 2 * k0 = k0 + k0 by ring,
          MulCert.word_split (2 ^ base) k0 k0, ← pow_mul]
      rw [h2step]
      have hrec := ih (n / 2) base (2 * k0) ((n % 2) * k0 + m0)
        (Nat.lor cur (Nat.shiftLeft cur (base * k0)))
        (MulCert.word (2 ^ base) ((n % 2) * k0 + m0) (fun _ => unit))
        unit hbase hunit hcur2 rfl (by rw [pow_succ'] at hn; omega)
      rw [hrec]
      have hcnt : n / 2 * (2 * k0) + (n % 2 * k0 + m0) = n * k0 + m0 := by
        have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
        calc
          n / 2 * (2 * k0) + (n % 2 * k0 + m0) = (2 * (n / 2) + n % 2) * k0 + m0 := by ring
          _ = n * k0 + m0 := by rw [hdm]
      rw [hcnt]

end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section SwarFusion
open Finset
open T784G4.Stage2.FusionBridge
theorem upsample2Word96_sound (f : ℕ → ℕ) (hf : ∀ c < 32768, f c < 2 ^ 96) :
    upsample2Word96 masksUpsample2 (word (2 ^ 96) 32768 f) =
      word (2 ^ 96) 65536 (fun u => if u % 2 = 0 then f (u / 2) else 0) := by
  unfold upsample2Word96 masksUpsample2
  have h1 : word (2 ^ 96) 32768 f = T784G4.Stage2.MulCert.word (2 ^ 96) (2 ^ 15) f := rfl
  rw [h1, T784G4.Stage2.MulCert.expandM_word 192 96 15 (by norm_num) (by norm_num) f (by simpa using hf)]
  have hreg := regroup 96 2 32768 (fun r c => if r = 0 then f c else 0)
  have h2 : T784G4.Stage2.MulCert.word (2 ^ 192) (2 ^ 15) f =
      word (2 ^ (96 * 2)) 32768 (fun c => word (2 ^ 96) 2 (fun r => if r = 0 then f c else 0)) := by
    apply Finset.sum_congr rfl
    intro c _
    simp [word, Finset.sum_range_succ]
  rw [h2, ← hreg]

theorem upsample4Word96_sound (f : ℕ → ℕ) (hf : ∀ c < 16384, f c < 2 ^ 96) :
    upsample4Word96 masksUpsample4 (word (2 ^ 96) 16384 f) =
      word (2 ^ 96) 65536 (fun u => if u % 4 = 0 then f (u / 4) else 0) := by
  unfold upsample4Word96 masksUpsample4
  have h1 : word (2 ^ 96) 16384 f = T784G4.Stage2.MulCert.word (2 ^ 96) (2 ^ 14) f := rfl
  rw [h1, T784G4.Stage2.MulCert.expandM_word 384 96 14 (by norm_num) (by norm_num) f (by simpa using hf)]
  have hreg := regroup 96 4 16384 (fun r c => if r = 0 then f c else 0)
  have h2 : T784G4.Stage2.MulCert.word (2 ^ 384) (2 ^ 14) f =
      word (2 ^ (96 * 4)) 16384 (fun c => word (2 ^ 96) 4 (fun r => if r = 0 then f c else 0)) := by
    apply Finset.sum_congr rfl
    intro c _
    simp [word, Finset.sum_range_succ]
  rw [h2, ← hreg]

end SwarFusion
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkExecB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_m2A : S2B1M2A :=
  let m00 := certPair36 400 true h1_36_0 h1_36_0
  let m01 := certPair36 400 false h1_36_0 h1_36_1
  let m02 := certPair36 400 false h1_36_0 h1_36_2
  let m03 := certPair36 400 false h1_36_0 h1_36_3
  let m04 := certPair36 400 false h1_36_0 h1_36_4
  let m05 := certPair36 400 false h1_36_0 h1_36_5
  let m11 := certPair36 400 true h1_36_1 h1_36_1
  let m12 := certPair36 400 false h1_36_1 h1_36_2
  { ok := m00.1 && m01.1 && m02.1 && m03.1 && m04.1 && m05.1 && m11.1 && m12.1
    m00 := m00.2, m01 := m01.2, m02 := m02.2, m03 := m03.2
    m04 := m04.2, m05 := m05.2, m11 := m11.2, m12 := m12.2 }

def computeBand1_m2B : S2B1M2B :=
  let m13 := certPair36 400 false h1_36_1 h1_36_3
  let m14 := certPair36 400 false h1_36_1 h1_36_4
  let m15 := certPair36 400 false h1_36_1 h1_36_5
  let m22 := certPair36 400 true h1_36_2 h1_36_2
  let m23 := certPair36 400 false h1_36_2 h1_36_3
  let m24 := certPair36 400 false h1_36_2 h1_36_4
  let m25 := certPair36 353 false h1_36_2 h1_36_5
  let m33 := certPair36 400 true h1_36_3 h1_36_3
  let m34 := certPair36 353 false h1_36_3 h1_36_4
  { ok := m13.1 && m14.1 && m15.1 && m22.1 && m23.1 && m24.1 && m25.1 && m33.1 && m34.1
    m13 := m13.2, m14 := m14.2, m15 := m15.2, m22 := m22.2, m23 := m23.2
    m24 := m24.2, m25 := m25.2, m33 := m33.2, m34 := m34.2 }

def computeBand1_h2Lo (a : S2B1M2A) (b : S2B1M2B) : Bool × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let a2_1 := certAdd2W 36 400 a.m00.2 a.m01.1
  let a2_2a := certAdd2W 36 400 a.m11.1 a.m01.2
  let a2_2 := certAdd2W 36 400 a2_2a.2 a.m02.1
  let a2_3a := certAdd2W 36 400 a.m11.2 a.m02.2
  let a2_3b := certAdd2W 36 400 a2_3a.2 a.m03.1
  let a2_3 := certAdd2W 36 400 a2_3b.2 a.m12.1
  let a2_4a := certAdd2W 36 400 b.m22.1 a.m03.2
  let a2_4b := certAdd2W 36 400 a2_4a.2 a.m12.2
  let a2_4c := certAdd2W 36 400 a2_4b.2 a.m04.1
  let a2_4 := certAdd2W 36 400 a2_4c.2 b.m13.1
  let ok := a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1 &&
    a2_4a.1 && a2_4b.1 && a2_4c.1 && a2_4.1
  (ok, a.m00.1, a2_1.2, a2_2.2, a2_3.2, a2_4.2)

def computeBand1_h2Hi (a : S2B1M2A) (b : S2B1M2B) : Bool × ℕ × ℕ × ℕ :=
  let a2_5a := certAdd2W 36 400 b.m22.2 a.m04.2
  let a2_5b := certAdd2W 36 400 a2_5a.2 b.m13.2
  let a2_5c := certAdd2W 36 400 a2_5b.2 a.m05.1
  let a2_5d := certAdd2W 36 400 a2_5c.2 b.m14.1
  let a2_5 := certAdd2W 36 400 a2_5d.2 b.m23.1
  let a2_6a := certAdd2W 36 400 b.m33.1 a.m05.2
  let a2_6b := certAdd2W 36 400 a2_6a.2 b.m14.2
  let a2_6c := certAdd2W 36 400 a2_6b.2 b.m23.2
  let a2_6d := certAdd2W 36 400 a2_6c.2 b.m15.1
  let a2_6 := certAdd2W 36 400 a2_6d.2 b.m24.1
  let a2_7a := certAdd2W 36 353 b.m33.2 b.m15.2
  let a2_7b := certAdd2W 36 353 a2_7a.2 b.m24.2
  let a2_7c := certAdd2W 36 353 a2_7b.2 b.m25.1
  let a2_7 := certAdd2W 36 353 a2_7c.2 b.m34.1
  (a2_5a.1 && a2_5b.1 && a2_5c.1 && a2_5d.1 && a2_5.1 &&
    a2_6a.1 && a2_6b.1 && a2_6c.1 && a2_6d.1 && a2_6.1 &&
    a2_7a.1 && a2_7b.1 && a2_7c.1 && a2_7.1,
   a2_5.2, a2_6.2, a2_7.2)

def computeBand1_k2 : S2B1H2 :=
  let a := computeBand1_m2A
  let b := computeBand1_m2B
  let lo := computeBand1_h2Lo a b
  let hi := computeBand1_h2Hi a b
  { ok := a.ok && b.ok && lo.1 && hi.1
    h0 := lo.2.1, h1 := lo.2.2.1, h2 := lo.2.2.2.1, h3 := lo.2.2.2.2.1, h4 := lo.2.2.2.2.2
    h5 := hi.2.1, h6 := hi.2.2.1, h7 := hi.2.2.2 }

end ChunkExecB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem mc_word_eq (B n : ℕ) (f : ℕ → ℕ) :
    T784G4.Stage2.MulCert.word B n f = T784G4.Stage2.FusionBridge.word B n f := rfl

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA2
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem raw_slice_word (w d startIdx win : ℕ) :
    Nat.land (Nat.shiftRight win (Nat.mul w startIdx)) (onesMask (Nat.mul w (2 ^ d))) =
      T784G4.Stage2.MulCert.word (2 ^ w) (2 ^ d) (fun i => lane w (startIdx + i) win) := by
  unfold onesMask
  change ((win >>> (w * startIdx)) &&& ((1 <<< (w * 2 ^ d)) - 1)) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hw0 : w = 0
  · subst hw0; simp [T784G4.Stage2.MulCert.word, lane, Nat.mod_one]
  · have hwpos : 0 < w := by omega
    by_cases hq : p / w < 2 ^ d
    · have hr : p % w < w := Nat.mod_lt p hwpos
      have hp : w * (p / w) + p % w = p := Nat.div_add_mod p w
      have hplt : p < w * 2 ^ d := by
        have h1 : w * (p / w + 1) ≤ w * 2 ^ d := Nat.mul_le_mul_left w (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1; omega
      rw [Nat.testBit_mod_two_pow, decide_eq_true hplt, Bool.true_and, Nat.testBit_div_two_pow]
      have hbw : (T784G4.Stage2.MulCert.word (2 ^ w) (2 ^ d) (fun i => lane w (startIdx + i) win)).testBit p =
          (lane w (startIdx + p / w) win).testBit (p % w) := by
        conv_lhs => rw [← hp]
        exact T784G4.Stage2.MulCert.bit_word (fun i _ => lane_lt_pow w (startIdx + i) win) hq hr
      rw [hbw]
      unfold lane
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
      congr 1
      have : w * (startIdx + p / w) = w * startIdx + w * (p / w) := Nat.mul_add _ _ _
      omega
    · have hpge : w * 2 ^ d ≤ p := by
        have : w * 2 ^ d ≤ w * (p / w) := Nat.mul_le_mul_left w (by omega)
        have : w * (p / w) ≤ p := Nat.mul_div_le p w
        omega
      rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega), Bool.false_and]
      have hlt : T784G4.Stage2.MulCert.word (2 ^ w) (2 ^ d) (fun i => lane w (startIdx + i) win) < 2 ^ p :=
        (T784G4.Stage2.MulCert.word_lt w (2 ^ d) _ (fun i _ => lane_lt_pow w (startIdx + i) win)).trans_le
          (Nat.pow_le_pow_right (by norm_num) hpge)
      rw [Nat.testBit_lt_two_pow hlt]

theorem sliceFine32To96_sound (startIdx win : ℕ) :
    sliceFine32To96 mkS2FusionCtx.ms32to96_16 startIdx win =
      word (2 ^ 96) 65536 (fun u => lane 32 (startIdx + u) win) := by
  unfold sliceFine32To96 mkS2FusionCtx
  dsimp only
  have hexp : (2097152 : ℕ) = Nat.mul 32 (2 ^ 16) := by norm_num
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  rw [hexp, raw_slice_word 32 16 startIdx win,
    T784G4.Stage2.MulCert.expandM_word 96 32 16 (by norm_num) (by norm_num) _
      (fun i _ => lane_lt_pow 32 (startIdx + i) win),
    h16, mc_word_eq]

theorem sliceFine36To96_sound (startIdx win : ℕ) :
    sliceFine36To96 mkS2FusionCtx.ms36to96_16 startIdx win =
      word (2 ^ 96) 65536 (fun u => lane 36 (startIdx + u) win) := by
  unfold sliceFine36To96 mkS2FusionCtx
  dsimp only
  have hexp : (2359296 : ℕ) = Nat.mul 36 (2 ^ 16) := by norm_num
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  rw [hexp, raw_slice_word 36 16 startIdx win,
    T784G4.Stage2.MulCert.expandM_word 96 36 16 (by norm_num) (by norm_num) _
      (fun i _ => lane_lt_pow 36 (startIdx + i) win),
    h16, mc_word_eq]

theorem sliceS2To96_sound (startC win : ℕ) :
    sliceS2To96 mkS2FusionCtx startC win =
      word (2 ^ 96) 65536 (fun u => if u % 2 = 0 then lane 36 (startC + u / 2) win else 0) := by
  unfold sliceS2To96 mkS2FusionCtx
  dsimp only
  have hexp : (1179648 : ℕ) = Nat.mul 36 (2 ^ 15) := by norm_num
  have h15 : (2 ^ 15 : ℕ) = 32768 := by norm_num
  rw [hexp, raw_slice_word 36 15 startC win,
    T784G4.Stage2.MulCert.expandM_word 96 36 15 (by norm_num) (by norm_num) _
      (fun i _ => lane_lt_pow 36 (startC + i) win),
    h15, mc_word_eq]
  exact upsample2Word96_sound (fun c => lane 36 (startC + c) win)
    (fun c _ => (lane_lt_pow 36 (startC + c) win).trans (by norm_num))

theorem sliceS4_36To96_sound (startC win : ℕ) :
    sliceS4_36To96 mkS2FusionCtx.ms36to96_14 mkS2FusionCtx.msUp4 startC win =
      word (2 ^ 96) 65536 (fun u => if u % 4 = 0 then lane 36 (startC + u / 4) win else 0) := by
  unfold sliceS4_36To96 mkS2FusionCtx
  dsimp only
  have hexp : (589824 : ℕ) = Nat.mul 36 (2 ^ 14) := by norm_num
  have h14 : (2 ^ 14 : ℕ) = 16384 := by norm_num
  rw [hexp, raw_slice_word 36 14 startC win,
    T784G4.Stage2.MulCert.expandM_word 96 36 14 (by norm_num) (by norm_num) _
      (fun i _ => lane_lt_pow 36 (startC + i) win),
    h14, mc_word_eq]
  exact upsample4Word96_sound (fun c => lane 36 (startC + c) win)
    (fun c _ => (lane_lt_pow 36 (startC + c) win).trans (by norm_num))

theorem sliceS4_32To96_sound (startC win : ℕ) :
    sliceS4_32To96 mkS2FusionCtx.ms32to96_14 mkS2FusionCtx.msUp4 startC win =
      word (2 ^ 96) 65536 (fun u => if u % 4 = 0 then lane 32 (startC + u / 4) win else 0) := by
  unfold sliceS4_32To96 mkS2FusionCtx
  dsimp only
  have hexp : (524288 : ℕ) = Nat.mul 32 (2 ^ 14) := by norm_num
  have h14 : (2 ^ 14 : ℕ) = 16384 := by norm_num
  rw [hexp, raw_slice_word 32 14 startC win,
    T784G4.Stage2.MulCert.expandM_word 96 32 14 (by norm_num) (by norm_num) _
      (fun i _ => lane_lt_pow 32 (startC + i) win),
    h14, mc_word_eq]
  exact upsample4Word96_sound (fun c => lane 32 (startC + c) win)
    (fun c _ => (lane_lt_pow 32 (startC + c) win).trans (by norm_num))

end FusionSoundA2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2ASec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_poly_mul_c0 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff i = conv (fun u => P.coeff u) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 0 i hL hi
  simpa using h

theorem b1_poly_mul_c1 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => Q.coeff u) L L (L + i) +
      conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
      conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 1 i hL hi
  simp only [show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 1 - 0 = 1 by rfl,
    show 1 - 1 - 0 = 0 by rfl] at h
  linarith

theorem b1_poly_mul_c2 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff (2 * L + i) =
      (((conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L (L + i) +
         conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L (L + i)) +
        conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L i) +
       conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L i) +
      conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 2 i hL hi
  simp only [show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 2 - 0 = 2 by rfl,
    show 2 - 1 = 1 by rfl, show 2 - 1 - 1 = 0 by rfl] at h
  rw [h]; ring

end Band1K2ASec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2BSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_m2A_elim (P : S2B1M2A → Prop)
    (h : ∀ (m00 m01 m02 m03 m04 m05 m11 m12 : Bool × ℕ × ℕ),
      m00 = certPair36 400 true h1_36_0 h1_36_0 →
      m01 = certPair36 400 false h1_36_0 h1_36_1 →
      m02 = certPair36 400 false h1_36_0 h1_36_2 →
      m03 = certPair36 400 false h1_36_0 h1_36_3 →
      m04 = certPair36 400 false h1_36_0 h1_36_4 →
      m05 = certPair36 400 false h1_36_0 h1_36_5 →
      m11 = certPair36 400 true h1_36_1 h1_36_1 →
      m12 = certPair36 400 false h1_36_1 h1_36_2 →
      P (S2B1M2A.mk (m00.1 && m01.1 && m02.1 && m03.1 && m04.1 && m05.1 && m11.1 && m12.1)
        m00.2 m01.2 m02.2 m03.2 m04.2 m05.2 m11.2 m12.2)) :
    P computeBand1_m2A := by
  let m00 := certPair36 400 true h1_36_0 h1_36_0
  let m01 := certPair36 400 false h1_36_0 h1_36_1
  let m02 := certPair36 400 false h1_36_0 h1_36_2
  let m03 := certPair36 400 false h1_36_0 h1_36_3
  let m04 := certPair36 400 false h1_36_0 h1_36_4
  let m05 := certPair36 400 false h1_36_0 h1_36_5
  let m11 := certPair36 400 true h1_36_1 h1_36_1
  let m12 := certPair36 400 false h1_36_1 h1_36_2
  exact h m00 m01 m02 m03 m04 m05 m11 m12 rfl rfl rfl rfl rfl rfl rfl rfl

theorem computeBand1_m2B_elim (P : S2B1M2B → Prop)
    (h : ∀ (m13 m14 m15 m22 m23 m24 m25 m33 m34 : Bool × ℕ × ℕ),
      m13 = certPair36 400 false h1_36_1 h1_36_3 →
      m14 = certPair36 400 false h1_36_1 h1_36_4 →
      m15 = certPair36 400 false h1_36_1 h1_36_5 →
      m22 = certPair36 400 true h1_36_2 h1_36_2 →
      m23 = certPair36 400 false h1_36_2 h1_36_3 →
      m24 = certPair36 400 false h1_36_2 h1_36_4 →
      m25 = certPair36 353 false h1_36_2 h1_36_5 →
      m33 = certPair36 400 true h1_36_3 h1_36_3 →
      m34 = certPair36 353 false h1_36_3 h1_36_4 →
      P (S2B1M2B.mk (m13.1 && m14.1 && m15.1 && m22.1 && m23.1 && m24.1 && m25.1 && m33.1 && m34.1)
        m13.2 m14.2 m15.2 m22.2 m23.2 m24.2 m25.2 m33.2 m34.2)) :
    P computeBand1_m2B := by
  let m13 := certPair36 400 false h1_36_1 h1_36_3
  let m14 := certPair36 400 false h1_36_1 h1_36_4
  let m15 := certPair36 400 false h1_36_1 h1_36_5
  let m22 := certPair36 400 true h1_36_2 h1_36_2
  let m23 := certPair36 400 false h1_36_2 h1_36_3
  let m24 := certPair36 400 false h1_36_2 h1_36_4
  let m25 := certPair36 353 false h1_36_2 h1_36_5
  let m33 := certPair36 400 true h1_36_3 h1_36_3
  let m34 := certPair36 353 false h1_36_3 h1_36_4
  exact h m13 m14 m15 m22 m23 m24 m25 m33 m34 rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem computeBand1_h2Lo_elim (a : S2B1M2A) (b : S2B1M2B)
    (P : Bool × ℕ × ℕ × ℕ × ℕ × ℕ → Prop)
    (h : ∀ (a2_1 a2_2a a2_2 a2_3a a2_3b a2_3 a2_4a a2_4b a2_4c a2_4 : Bool × ℕ),
      a2_1 = certAdd2W 36 400 a.m00.2 a.m01.1 →
      a2_2a = certAdd2W 36 400 a.m11.1 a.m01.2 →
      a2_2 = certAdd2W 36 400 a2_2a.2 a.m02.1 →
      a2_3a = certAdd2W 36 400 a.m11.2 a.m02.2 →
      a2_3b = certAdd2W 36 400 a2_3a.2 a.m03.1 →
      a2_3 = certAdd2W 36 400 a2_3b.2 a.m12.1 →
      a2_4a = certAdd2W 36 400 b.m22.1 a.m03.2 →
      a2_4b = certAdd2W 36 400 a2_4a.2 a.m12.2 →
      a2_4c = certAdd2W 36 400 a2_4b.2 a.m04.1 →
      a2_4 = certAdd2W 36 400 a2_4c.2 b.m13.1 →
      P (a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1 &&
          a2_4a.1 && a2_4b.1 && a2_4c.1 && a2_4.1,
        a.m00.1, a2_1.2, a2_2.2, a2_3.2, a2_4.2)) :
    P (computeBand1_h2Lo a b) := by
  let a2_1 := certAdd2W 36 400 a.m00.2 a.m01.1
  let a2_2a := certAdd2W 36 400 a.m11.1 a.m01.2
  let a2_2 := certAdd2W 36 400 a2_2a.2 a.m02.1
  let a2_3a := certAdd2W 36 400 a.m11.2 a.m02.2
  let a2_3b := certAdd2W 36 400 a2_3a.2 a.m03.1
  let a2_3 := certAdd2W 36 400 a2_3b.2 a.m12.1
  let a2_4a := certAdd2W 36 400 b.m22.1 a.m03.2
  let a2_4b := certAdd2W 36 400 a2_4a.2 a.m12.2
  let a2_4c := certAdd2W 36 400 a2_4b.2 a.m04.1
  let a2_4 := certAdd2W 36 400 a2_4c.2 b.m13.1
  exact h a2_1 a2_2a a2_2 a2_3a a2_3b a2_3 a2_4a a2_4b a2_4c a2_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band1K2BSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2CSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_h2Hi_elim (a : S2B1M2A) (b : S2B1M2B) (P : Bool × ℕ × ℕ × ℕ → Prop)
    (h : ∀ (a2_5a a2_5b a2_5c a2_5d a2_5 a2_6a a2_6b a2_6c a2_6d a2_6 a2_7a a2_7b a2_7c a2_7 : Bool × ℕ),
      a2_5a = certAdd2W 36 400 b.m22.2 a.m04.2 →
      a2_5b = certAdd2W 36 400 a2_5a.2 b.m13.2 →
      a2_5c = certAdd2W 36 400 a2_5b.2 a.m05.1 →
      a2_5d = certAdd2W 36 400 a2_5c.2 b.m14.1 →
      a2_5 = certAdd2W 36 400 a2_5d.2 b.m23.1 →
      a2_6a = certAdd2W 36 400 b.m33.1 a.m05.2 →
      a2_6b = certAdd2W 36 400 a2_6a.2 b.m14.2 →
      a2_6c = certAdd2W 36 400 a2_6b.2 b.m23.2 →
      a2_6d = certAdd2W 36 400 a2_6c.2 b.m15.1 →
      a2_6 = certAdd2W 36 400 a2_6d.2 b.m24.1 →
      a2_7a = certAdd2W 36 353 b.m33.2 b.m15.2 →
      a2_7b = certAdd2W 36 353 a2_7a.2 b.m24.2 →
      a2_7c = certAdd2W 36 353 a2_7b.2 b.m25.1 →
      a2_7 = certAdd2W 36 353 a2_7c.2 b.m34.1 →
      P (a2_5a.1 && a2_5b.1 && a2_5c.1 && a2_5d.1 && a2_5.1 &&
          a2_6a.1 && a2_6b.1 && a2_6c.1 && a2_6d.1 && a2_6.1 &&
          a2_7a.1 && a2_7b.1 && a2_7c.1 && a2_7.1, a2_5.2, a2_6.2, a2_7.2)) :
    P (computeBand1_h2Hi a b) := by
  let a2_5a := certAdd2W 36 400 b.m22.2 a.m04.2
  let a2_5b := certAdd2W 36 400 a2_5a.2 b.m13.2
  let a2_5c := certAdd2W 36 400 a2_5b.2 a.m05.1
  let a2_5d := certAdd2W 36 400 a2_5c.2 b.m14.1
  let a2_5 := certAdd2W 36 400 a2_5d.2 b.m23.1
  let a2_6a := certAdd2W 36 400 b.m33.1 a.m05.2
  let a2_6b := certAdd2W 36 400 a2_6a.2 b.m14.2
  let a2_6c := certAdd2W 36 400 a2_6b.2 b.m23.2
  let a2_6d := certAdd2W 36 400 a2_6c.2 b.m15.1
  let a2_6 := certAdd2W 36 400 a2_6d.2 b.m24.1
  let a2_7a := certAdd2W 36 353 b.m33.2 b.m15.2
  let a2_7b := certAdd2W 36 353 a2_7a.2 b.m24.2
  let a2_7c := certAdd2W 36 353 a2_7b.2 b.m25.1
  let a2_7 := certAdd2W 36 353 a2_7c.2 b.m34.1
  exact h a2_5a a2_5b a2_5c a2_5d a2_5 a2_6a a2_6b a2_6c a2_6d a2_6 a2_7a a2_7b a2_7c a2_7
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band1K2CSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A0
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem poly_mul_k3_below5 (P Q : ℕ[X]) (L : ℕ) (hL : 0 < L) (w : ℕ → ℝ) :
    (∑ j ∈ range (5 * L), w j * ((P * Q).coeff j : ℝ)) =
      (∑ j ∈ range (2 * L), w j * (conv (fun u => P.coeff u) (fun u => Q.coeff u) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (L + j) * (conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (2 * L + j) * (conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (3 * L + j) * (conv (fun u => P.coeff u) (fun u => Q.coeff (3 * L + u)) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (L + j) * (conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (2 * L + j) * (conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (3 * L + j) * (conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (2 * L + u)) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (2 * L + j) * (conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (3 * L + j) * (conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (L + u)) L L j : ℝ)) +
      (∑ j ∈ range (2 * L), w (3 * L + j) * (conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff u) L L j : ℝ)) +
      (∑ i ∈ range L, w (4 * L + i) *
        ((((conv (fun u => P.coeff u) (fun u => Q.coeff (4 * L + u)) L L i +
            conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (3 * L + u)) L L i) +
           conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (2 * L + u)) L L i) +
          conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff (L + u)) L L i) +
         conv (fun u => P.coeff (4 * L + u)) (fun u => Q.coeff u) L L i : ℕ)) := by
  have hsplit5 : ∑ j ∈ range (5 * L), w j * ((P * Q).coeff j : ℝ) =
      (∑ i ∈ range L, w i * ((P * Q).coeff i : ℝ)) +
      (∑ i ∈ range L, w (L + i) * ((P * Q).coeff (L + i) : ℝ)) +
      (∑ i ∈ range L, w (2 * L + i) * ((P * Q).coeff (2 * L + i) : ℝ)) +
      (∑ i ∈ range L, w (3 * L + i) * ((P * Q).coeff (3 * L + i) : ℝ)) +
      (∑ i ∈ range L, w (4 * L + i) * ((P * Q).coeff (4 * L + i) : ℝ)) := by
    rw [show 5 * L = 4 * L + L by ring, Finset.sum_range_add,
      show 4 * L = 3 * L + L by ring, Finset.sum_range_add,
      show 3 * L = 2 * L + L by ring, Finset.sum_range_add,
      show 2 * L = L + L by ring, Finset.sum_range_add]
  have h2L : ∀ (s : ℕ) (f : ℕ → ℕ),
      ∑ j ∈ range (2 * L), w (s * L + j) * (f j : ℝ) =
      (∑ i ∈ range L, w (s * L + i) * (f i : ℝ)) +
      (∑ i ∈ range L, w ((s + 1) * L + i) * (f (L + i) : ℝ)) := by
    intro s f
    rw [show 2 * L = L + L by ring, Finset.sum_range_add]
    refine congrArg ((∑ i ∈ range L, w (s * L + i) * (f i : ℝ)) + ·) ?_
    refine Finset.sum_congr rfl fun i _ => by rw [show s * L + (L + i) = (s + 1) * L + i by ring]
  have hc0 : ∀ i ∈ range L, (P * Q).coeff i = conv (fun u => P.coeff u) (fun u => Q.coeff u) L L i := fun i hi =>
    b1_poly_mul_c0 P Q L i hL (Finset.mem_range.mp hi)
  have hc1 : ∀ i ∈ range L, (P * Q).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => Q.coeff u) L L (L + i) +
      conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
      conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i := fun i hi =>
    b1_poly_mul_c1 P Q L i hL (Finset.mem_range.mp hi)
  have hc2 : ∀ i ∈ range L, (P * Q).coeff (2 * L + i) =
      (((conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L (L + i) +
         conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L (L + i)) +
        conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L i) +
       conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L i) +
      conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L i := fun i hi =>
    b1_poly_mul_c2 P Q L i hL (Finset.mem_range.mp hi)
  have hc3 : ∀ i ∈ range L, (P * Q).coeff (3 * L + i) =
      ((conv (fun u => P.coeff u) (fun u => Q.coeff (3 * L + u)) L L i +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (2 * L + u)) L L i +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (L + u)) L L i +
        conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff u) L L i) +
       (conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L (L + i) +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L (L + i) +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L (L + i))) := by
    intro i hi
    have h := poly_mul_coeff_chunks P Q L 3 i hL (Finset.mem_range.mp hi)
    simp only [show (3 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, zero_mul, one_mul,
      show 3 - 0 = 3 by rfl, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
      show 3 - 1 - 2 = 0 by rfl] at h
    rw [h]
  have hc4 : ∀ i ∈ range L, (P * Q).coeff (4 * L + i) =
      ((conv (fun u => P.coeff u) (fun u => Q.coeff (4 * L + u)) L L i +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (3 * L + u)) L L i +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (2 * L + u)) L L i +
        conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff (L + u)) L L i +
        conv (fun u => P.coeff (4 * L + u)) (fun u => Q.coeff u) L L i) +
       (conv (fun u => P.coeff u) (fun u => Q.coeff (3 * L + u)) L L (L + i) +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (2 * L + u)) L L (L + i) +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (L + u)) L L (L + i) +
        conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff u) L L (L + i))) := by
    intro i hi
    have h := poly_mul_coeff_chunks P Q L 4 i hL (Finset.mem_range.mp hi)
    simp only [show (4 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, zero_mul, one_mul,
      show 4 - 0 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      show 4 - 1 - 3 = 0 by rfl] at h
    rw [h]
  have hs0 : (∑ i ∈ range L, w i * ((P * Q).coeff i : ℝ)) =
      ∑ i ∈ range L, w i * (conv (fun u => P.coeff u) (fun u => Q.coeff u) L L i : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hc0 i hi]
  have hs1 : (∑ i ∈ range L, w (L + i) * ((P * Q).coeff (L + i) : ℝ)) =
      ∑ i ∈ range L, w (L + i) * ((conv (fun u => P.coeff u) (fun u => Q.coeff u) L L (L + i) +
        conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hc1 i hi]
  have hs2 : (∑ i ∈ range L, w (2 * L + i) * ((P * Q).coeff (2 * L + i) : ℝ)) =
      ∑ i ∈ range L, w (2 * L + i) * (((((conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L (L + i) +
         conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L (L + i)) +
        conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L i) +
       conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L i) +
      conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L i : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hc2 i hi]
  have hs3 : (∑ i ∈ range L, w (3 * L + i) * ((P * Q).coeff (3 * L + i) : ℝ)) =
      ∑ i ∈ range L, w (3 * L + i) * (((conv (fun u => P.coeff u) (fun u => Q.coeff (3 * L + u)) L L i +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (2 * L + u)) L L i +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (L + u)) L L i +
        conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff u) L L i) +
       (conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L (L + i) +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L (L + i) +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L (L + i)) : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hc3 i hi]
  have hs4 : (∑ i ∈ range L, w (4 * L + i) * ((P * Q).coeff (4 * L + i) : ℝ)) =
      ∑ i ∈ range L, w (4 * L + i) * (((conv (fun u => P.coeff u) (fun u => Q.coeff (4 * L + u)) L L i +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (3 * L + u)) L L i +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (2 * L + u)) L L i +
        conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff (L + u)) L L i +
        conv (fun u => P.coeff (4 * L + u)) (fun u => Q.coeff u) L L i) +
       (conv (fun u => P.coeff u) (fun u => Q.coeff (3 * L + u)) L L (L + i) +
        conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (2 * L + u)) L L (L + i) +
        conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff (L + u)) L L (L + i) +
        conv (fun u => P.coeff (3 * L + u)) (fun u => Q.coeff u) L L (L + i)) : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hc4 i hi]
  rw [hsplit5, hs0, hs1, hs2, hs3, hs4]
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  have h2L0 : ∀ f : ℕ → ℕ, ∑ j ∈ range (2 * L), w j * (f j : ℝ) =
      (∑ i ∈ range L, w i * (f i : ℝ)) + ∑ i ∈ range L, w (L + i) * (f (L + i) : ℝ) := by
    intro f; have h := h2L 0 f
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h
    exact h
  have h2L1 : ∀ f : ℕ → ℕ, ∑ j ∈ range (2 * L), w (L + j) * (f j : ℝ) =
      (∑ i ∈ range L, w (L + i) * (f i : ℝ)) + ∑ i ∈ range L, w (2 * L + i) * (f (L + i) : ℝ) := by
    intro f; have h := h2L 1 f
    simp only [Nat.one_mul, show (1 : ℕ) + 1 = 2 by rfl] at h
    exact h
  rw [h2L0, h2L1, h2L1, h2L 2, h2L 2, h2L 2, h2L 3, h2L 3, h2L 3, h2L 3]
  simp only [show 2 + 1 = 3 by rfl, show 3 + 1 = 4 by rfl]
  ring

end Band1K3A0
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def certPairLo (w : ℕ) (cm : S2CertMask) (m2w : ℕ) (isSqr : Bool) (X dX Y dY : ℕ) :
    Bool × ℕ :=
  let p := if isSqr then Nat.pow X 2 else Nat.mul X Y
  let dp := dsumChunk2 w m2w cm.d2 p
  let lo := Nat.land p cm.maskM
  (Nat.beq dp (Nat.mul dX dY), lo)

def certAddMask3 (cm : S2CertMask) (A B : ℕ) : Bool × ℕ :=
  certAddClean3 cm (Nat.land A cm.maskM) (Nat.land B cm.maskM)

def certAddMaskR3 (cm : S2CertMask) (A B : ℕ) : Bool × ℕ :=
  certAddClean3 cm A (Nat.land B cm.maskM)

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA3
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def hat2Wide (w maskEven prevLast X : ℕ) : ℕ :=
  let prev := Nat.land (Nat.add (Nat.shiftLeft X w) prevLast) maskEven
  let even := Nat.land X maskEven
  let odd := Nat.land (Nat.shiftRight X w) maskEven
  Nat.add (Nat.add prev (Nat.shiftLeft even 1)) odd

theorem two_mul_add_one_lt_a3 {a b : ℕ} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * a + 1 < 2 * (a + 1) := by
    rw [Nat.mul_succ]; exact Nat.lt_succ_self (2 * a + 1)
  exact h1.trans_le (Nat.mul_le_mul_left 2 h)

theorem two_mul_succ_sub_one_lt {c' L : ℕ} (hc : c' + 1 < L) :
    2 * (c' + 1) - 1 < 2 * L := by
  have h1 : 2 * (c' + 1) - 1 < 2 * (c' + 1) :=
    Nat.sub_lt (Nat.mul_pos two_pos (Nat.succ_pos c')) Nat.zero_lt_one
  exact h1.trans_le (Nat.mul_le_mul_left 2 hc.le)

theorem land_rep_2w (w L A : ℕ) (h : ℕ → ℕ) (hw : 0 < w)
    (hh : ∀ c < L, h c < 2 ^ w)
    (hbit : ∀ c < L, ∀ r < w, A.testBit (2 * w * c + r) = (h c).testBit r) :
    Nat.land A (HatBase.rep (2 * w) L (2 ^ w - 1)) = HatBase.word (2 ^ (2 * w)) L h := by
  have hw2 : 0 < 2 * w := Nat.mul_pos two_pos hw
  have hwle : w ≤ 2 * w := Nat.le_mul_of_pos_left w two_pos
  have hh2 : ∀ c < L, h c < 2 ^ (2 * w) := fun c hc =>
    (hh c hc).trans_le (Nat.pow_le_pow_right (by norm_num) hwle)
  have hm1 : 2 ^ w - 1 < 2 ^ (2 * w) :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)
      (Nat.pow_le_pow_right (by norm_num) hwle)
  apply Nat.eq_of_testBit_eq
  intro p
  change (A &&& HatBase.rep (2 * w) L (2 ^ w - 1)).testBit p = _
  rw [Nat.testBit_and]
  by_cases hp : p < 2 * w * L
  · let c := p / (2 * w)
    let r := p % (2 * w)
    have hc : c < L := Nat.div_lt_of_lt_mul (mul_comm (2 * w) L ▸ hp)
    have hr : r < 2 * w := Nat.mod_lt p hw2
    have hp_eq : p = 2 * w * c + r := (Nat.div_add_mod p (2 * w)).symm
    rw [hp_eq, HatBase.rep_bit (2 * w) L _ c r hw2 hm1 hc hr,
      HatBase.bit_word hh2 hc hr, Nat.testBit_two_pow_sub_one]
    by_cases hrw : r < w
    · simp only [hrw, decide_true, Bool.and_true]
      exact hbit c hc r hrw
    · simp only [hrw, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hh c hc).trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hrw)))).symm
  · have hbig : 2 ^ (2 * w * L) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hp)
    have hm_lt : HatBase.rep (2 * w) L (2 ^ w - 1) < 2 ^ (2 * w * L) := by
      rw [HatBase.rep_eq (2 * w) L _ hw2]
      exact HatBase.word_lt (2 * w) L _ (fun _ _ => hm1)
    rw [Nat.testBit_lt_two_pow (hm_lt.trans_le hbig), Bool.and_false,
      Nat.testBit_lt_two_pow ((HatBase.word_lt (2 * w) L _ hh2).trans_le hbig)]

theorem hat2Wide_word (w L : ℕ) (hw : 0 < w)
    (g : ℕ → ℕ) (prevLast X : ℕ)
    (hprev : prevLast < 2 ^ w)
    (hg : ∀ i < 2 * L, g i < 2 ^ w)
    (hX : X = HatBase.word (2 ^ w) (2 * L) g) :
    hat2Wide w (HatBase.rep (2 * w) L (2 ^ w - 1)) prevLast X =
      HatBase.word (2 ^ (2 * w)) L (fun c =>
        (if c = 0 then prevLast else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)) := by
  have heven : Nat.land X (HatBase.rep (2 * w) L (2 ^ w - 1)) =
      HatBase.word (2 ^ (2 * w)) L (fun c => g (2 * c)) := by
    refine land_rep_2w w L X (fun c => g (2 * c)) hw
      (fun c hc => hg (2 * c) (Nat.mul_lt_mul_of_pos_left hc two_pos)) (fun c hc r hr => ?_)
    rw [hX, show 2 * w * c + r = w * (2 * c) + r by ring]
    exact HatBase.bit_word hg (Nat.mul_lt_mul_of_pos_left hc two_pos) hr
  have hodd : Nat.land (Nat.shiftRight X w) (HatBase.rep (2 * w) L (2 ^ w - 1)) =
      HatBase.word (2 ^ (2 * w)) L (fun c => g (2 * c + 1)) := by
    refine land_rep_2w w L (Nat.shiftRight X w) (fun c => g (2 * c + 1)) hw
      (fun c hc => hg (2 * c + 1) (two_mul_add_one_lt_a3 hc)) (fun c hc r hr => ?_)
    change (X >>> w).testBit (2 * w * c + r) = _
    rw [Nat.testBit_shiftRight, hX, show w + (2 * w * c + r) = w * (2 * c + 1) + r by ring]
    exact HatBase.bit_word hg (two_mul_add_one_lt_a3 hc) hr
  have hprev_eq : Nat.land (Nat.add (Nat.shiftLeft X w) prevLast) (HatBase.rep (2 * w) L (2 ^ w - 1)) =
      HatBase.word (2 ^ (2 * w)) L (fun c => if c = 0 then prevLast else g (2 * c - 1)) := by
    have hfn_lt : ∀ c < L, (if c = 0 then prevLast else g (2 * c - 1)) < 2 ^ w := by
      intro c hc
      cases c with
      | zero => exact hprev
      | succ c' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hg _ (two_mul_succ_sub_one_lt hc)
    refine land_rep_2w w L (Nat.add (Nat.shiftLeft X w) prevLast) _ hw hfn_lt (fun c hc r hr => ?_)
    have hsh : Nat.add (Nat.shiftLeft X w) prevLast = prevLast + 2 ^ w * X := by
      change (X <<< w) + prevLast = _
      rw [Nat.shiftLeft_eq, mul_comm, add_comm]
    rw [hsh]
    cases c with
    | zero =>
      simp only [mul_zero, zero_add, ↓reduceIte]
      have hmod : (prevLast + 2 ^ w * X) % 2 ^ w = prevLast := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hprev]
      have e := congrArg (fun z : ℕ => z.testBit r) hmod
      rwa [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and] at e
    | succ c' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hdiv : (prevLast + 2 ^ w * X) / 2 ^ w = X := by
        rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hprev, add_zero]
      have hp_eq : 2 * w * (c' + 1) + r = (w * (2 * c' + 1) + r) + w := by ring
      have h2m1 : 2 * (c' + 1) - 1 = 2 * c' + 1 := by
        rw [Nat.mul_succ, show 2 * c' + 2 = (2 * c' + 1) + 1 by ring, Nat.add_sub_cancel]
      have hlt : 2 * c' + 1 < 2 * L := h2m1 ▸ two_mul_succ_sub_one_lt hc
      rw [hp_eq, ← Nat.testBit_div_two_pow, hdiv, hX, h2m1]
      exact HatBase.bit_word hg hlt hr
  have heven_sh : Nat.shiftLeft (Nat.land X (HatBase.rep (2 * w) L (2 ^ w - 1))) 1 =
      HatBase.word (2 ^ (2 * w)) L (fun c => 2 * g (2 * c)) := by
    change (Nat.land X _) <<< 1 = _
    rw [heven, Nat.shiftLeft_eq, pow_one, HatBase.word_mul_right]
    exact HatBase.word_congr _ _ (fun c _ => mul_comm _ _)
  unfold hat2Wide
  dsimp only
  rw [hprev_eq, heven_sh, hodd]
  change (HatBase.word (2 ^ (2 * w)) L _ + HatBase.word (2 ^ (2 * w)) L _) +
    HatBase.word (2 ^ (2 * w)) L _ = _
  rw [HatBase.word_add, HatBase.word_add]

end BandFastA3
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B4C6H where
  ok6 : Bool
  c6_0 : ℕ
  c6_1 : ℕ
  c60d : ℕ × ℕ

def computeBand4_c6Fast (cm135 : S2CertMask) (x : S2B4C24H) : S2B4C6H :=
  let m4 := certPairFull 60 cm135 false x.c40d.1 x.c40d.2 x.c20d.1 x.c20d.2
  let m5 := certPairFull 60 cm135 false x.c40d.1 x.c40d.2 x.c21d.1 x.c21d.2
  let m6 := certPairFull 60 cm135 false x.c41d.1 x.c41d.2 x.c20d.1 x.c20d.2
  let a6_1a := certAddClean3 cm135 m4.2.2.2.1 m5.2.1
  let a6_1 := certAddClean3 cm135 a6_1a.2 m6.2.1
  { ok6 := m4.1 && m5.1 && m6.1 && a6_1a.1 && a6_1.1
    c6_0 := m4.2.1, c6_1 := a6_1.2, c60d := (m4.2.1, m4.2.2.1) }

def computeBand4_c78Fast (cm135 cm5 cm10 : S2CertMask) (m2w5 m2w10 : ℕ)
    (c4_0 d0_1 dx0 raw0 c1_1 : ℕ) (c6 : S2B4C6H) : S2B4C678 :=
  let m7 := certPairFull 60 cm135 false c6.c60d.1 c6.c60d.2 d0_1 dx0
  let p60_5 := mkPairD 60 cm5 c6.c6_0
  let p11_5 := mkPairD 60 cm5 c1_1
  let p61_5 := mkPairD 60 cm5 c6.c6_1
  let p10_5 := mkPairD 60 cm5 raw0
  let m8 := certPairLo 60 cm5 m2w5 false p60_5.1 p60_5.2 p11_5.1 p11_5.2
  let m9 := certPairLo 60 cm5 m2w5 false p61_5.1 p61_5.2 p10_5.1 p10_5.2
  let a7_1a := certAddMask3 cm5 m7.2.2.2.1 m8.2
  let a7_1 := certAddClean3 cm5 a7_1a.2 m9.2
  let p40_10 := mkPairD 60 cm10 c4_0
  let m10 := certPairLo 60 cm10 m2w10 true p40_10.1 p40_10.2 p40_10.1 p40_10.2
  { ok := c6.ok6 && m7.1 && m8.1 && m9.1 && a7_1a.1 && a7_1.1 && m10.1
    c6_0 := c6.c6_0, c6_1 := c6.c6_1
    c7_0 := m7.2.1, c7_1 := a7_1.2, c8_0 := m10.2 }

def computeBand4_c678Aux (x : S2B4C24) (c1_0 c1_1 : ℕ) : S2B4C678 :=
  let m4 := certPair60 135 false x.c4_0 x.c2_0
  let m5 := certPair60 135 false x.c4_0 x.c2_1
  let m6 := certPair60 135 false x.c4_1 x.c2_0
  let a6_1a := certAddW 60 135 m4.2.2 m5.2.1
  let a6_1 := certAddW 60 135 a6_1a.2 m6.2.1
  let m7 := certPair60 135 false m4.2.1 c1_0
  let m8 := certPair60 5 false m4.2.1 c1_1
  let m9 := certPair60 5 false a6_1.2 c1_0
  let a7_1a := certAddW 60 5 m7.2.2 m8.2.1
  let a7_1 := certAddW 60 5 a7_1a.2 m9.2.1
  let m10 := certPair60 10 true x.c4_0 x.c4_0
  { ok := m4.1 && m5.1 && m6.1 && a6_1a.1 && a6_1.1 &&
      m7.1 && m8.1 && m9.1 && a7_1a.1 && a7_1.1 && m10.1
    c6_0 := m4.2.1, c6_1 := a6_1.2
    c7_0 := m7.2.1, c7_1 := a7_1.2, c8_0 := m10.2.1 }

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand2_k5Fast (cm316 cm166 : S2CertMask) (m2w166 : ℕ)
    (k4_0 k4_1 c1_0 c1_1 : ℕ × ℕ)
    (k4_0s k4_1s k4_2s c1_0s c1_1s c1_2s : ℕ × ℕ) : S2B2K5 :=
  let m12 := certPairFull 48 cm316 false k4_0.1 k4_0.2 c1_1.1 c1_1.2
  let m13 := certPairFull 48 cm316 false k4_1.1 k4_1.2 c1_0.1 c1_0.2
  let m14 := certPairLo 48 cm166 m2w166 false k4_0s.1 k4_0s.2 c1_2s.1 c1_2s.2
  let m15 := certPairLo 48 cm166 m2w166 false k4_1s.1 k4_1s.2 c1_1s.1 c1_1s.2
  let m16 := certPairLo 48 cm166 m2w166 false k4_2s.1 k4_2s.2 c1_0s.1 c1_0s.2
  let a5_1 := certAddClean3 cm316 m12.2.1 m13.2.1
  let a5_2a := certAddMask3 cm166 m12.2.2.2.1 m13.2.2.2.1
  let a5_2b := certAddClean3 cm166 a5_2a.2 m14.2
  let a5_2c := certAddClean3 cm166 a5_2b.2 m15.2
  let a5_2 := certAddClean3 cm166 a5_2c.2 m16.2
  { ok := m12.1 && m13.1 && m14.1 && m15.1 && m16.1 &&
      a5_1.1 && a5_2a.1 && a5_2b.1 && a5_2c.1 && a5_2.1
    c5_1 := a5_1.2, c5_2 := a5_2.2 }
end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B1H1_400 where
  d0 : ℕ × ℕ
  d1 : ℕ × ℕ
  d2 : ℕ × ℕ
  d3 : ℕ × ℕ
  d4 : ℕ × ℕ
  d5 : ℕ × ℕ

structure S2B1H1_rem where
  d2_353 : ℕ × ℕ
  d3_353 : ℕ × ℕ
  d4_353 : ℕ × ℕ
  d5_353 : ℕ × ℕ
  d0_234 : ℕ × ℕ
  d1_234 : ℕ × ℕ
  d2_234 : ℕ × ℕ
  d3_234 : ℕ × ℕ
  d4_234 : ℕ × ℕ
  d5_234 : ℕ × ℕ

def mkB1H1_400 (cm400 : S2CertMask) (h0 h1 h2 h3 h4 h5 : ℕ) : S2B1H1_400 :=
  { d0 := mkPairD 36 cm400 h0, d1 := mkPairD 36 cm400 h1, d2 := mkPairD 36 cm400 h2
    d3 := mkPairD 36 cm400 h3, d4 := mkPairD 36 cm400 h4, d5 := mkPairD 36 cm400 h5 }

def mkB1H1_rem (cm353 cm234 : S2CertMask) (h0 h1 h2 h3 h4 h5 : ℕ) : S2B1H1_rem :=
  { d2_353 := mkPairD 36 cm353 h2, d3_353 := mkPairD 36 cm353 h3
    d4_353 := mkPairD 36 cm353 h4, d5_353 := mkPairD 36 cm353 h5
    d0_234 := mkPairD 36 cm234 h0, d1_234 := mkPairD 36 cm234 h1
    d2_234 := mkPairD 36 cm234 h2, d3_234 := mkPairD 36 cm234 h3
    d4_234 := mkPairD 36 cm234 h4, d5_234 := mkPairD 36 cm234 h5 }

structure S2B1M2BD where
  ok : Bool
  m13 : ℕ × ℕ × ℕ × ℕ
  m14 : ℕ × ℕ × ℕ × ℕ
  m15 : ℕ × ℕ × ℕ × ℕ
  m22 : ℕ × ℕ × ℕ × ℕ
  m23 : ℕ × ℕ × ℕ × ℕ
  m24 : ℕ × ℕ × ℕ × ℕ
  m25 : ℕ × ℕ
  m33 : ℕ × ℕ × ℕ × ℕ
  m34 : ℕ × ℕ

def computeBand1_m2AFast (cm400 : S2CertMask) (d : S2B1H1_400) : S2B1M2AD :=
  let m00 := certPairFull 36 cm400 true d.d0.1 d.d0.2 d.d0.1 d.d0.2
  let m01 := certPairFull 36 cm400 false d.d0.1 d.d0.2 d.d1.1 d.d1.2
  let m02 := certPairFull 36 cm400 false d.d0.1 d.d0.2 d.d2.1 d.d2.2
  let m03 := certPairFull 36 cm400 false d.d0.1 d.d0.2 d.d3.1 d.d3.2
  let m04 := certPairFull 36 cm400 false d.d0.1 d.d0.2 d.d4.1 d.d4.2
  let m05 := certPairFull 36 cm400 false d.d0.1 d.d0.2 d.d5.1 d.d5.2
  let m11 := certPairFull 36 cm400 true d.d1.1 d.d1.2 d.d1.1 d.d1.2
  let m12 := certPairFull 36 cm400 false d.d1.1 d.d1.2 d.d2.1 d.d2.2
  { ok := m00.1 && m01.1 && m02.1 && m03.1 && m04.1 && m05.1 && m11.1 && m12.1
    m00 := m00.2, m01 := m01.2, m02 := m02.2, m03 := m03.2
    m04 := m04.2, m05 := m05.2, m11 := m11.2, m12 := m12.2 }

def computeBand1_m2BFast (cm400 cm353 : S2CertMask) (d : S2B1H1_400) (r : S2B1H1_rem) : S2B1M2BD :=
  let m13 := certPairFull 36 cm400 false d.d1.1 d.d1.2 d.d3.1 d.d3.2
  let m14 := certPairFull 36 cm400 false d.d1.1 d.d1.2 d.d4.1 d.d4.2
  let m15 := certPairFull 36 cm400 false d.d1.1 d.d1.2 d.d5.1 d.d5.2
  let m22 := certPairFull 36 cm400 true d.d2.1 d.d2.2 d.d2.1 d.d2.2
  let m23 := certPairFull 36 cm400 false d.d2.1 d.d2.2 d.d3.1 d.d3.2
  let m24 := certPairFull 36 cm400 false d.d2.1 d.d2.2 d.d4.1 d.d4.2
  let m25 := certPairFull 36 cm353 false r.d2_353.1 r.d2_353.2 r.d5_353.1 r.d5_353.2
  let m33 := certPairFull 36 cm400 true d.d3.1 d.d3.2 d.d3.1 d.d3.2
  let m34 := certPairFull 36 cm353 false r.d3_353.1 r.d3_353.2 r.d4_353.1 r.d4_353.2
  { ok := m13.1 && m14.1 && m15.1 && m22.1 && m23.1 && m24.1 && m25.1 && m33.1 && m34.1
    m13 := m13.2, m14 := m14.2, m15 := m15.2, m22 := m22.2, m23 := m23.2
    m24 := m24.2, m25 := (m25.2.1, m25.2.2.2.1), m33 := m33.2, m34 := (m34.2.1, m34.2.2.2.1) }

def computeBand1_m2AAux (h0 h1 h2 h3 h4 h5 : ℕ) : S2B1M2A :=
  let m00 := certPair36 400 true h0 h0
  let m01 := certPair36 400 false h0 h1
  let m02 := certPair36 400 false h0 h2
  let m03 := certPair36 400 false h0 h3
  let m04 := certPair36 400 false h0 h4
  let m05 := certPair36 400 false h0 h5
  let m11 := certPair36 400 true h1 h1
  let m12 := certPair36 400 false h1 h2
  { ok := m00.1 && m01.1 && m02.1 && m03.1 && m04.1 && m05.1 && m11.1 && m12.1
    m00 := m00.2, m01 := m01.2, m02 := m02.2, m03 := m03.2
    m04 := m04.2, m05 := m05.2, m11 := m11.2, m12 := m12.2 }

def computeBand1_m2BAux (h1 h2 h3 h4 h5 : ℕ) : S2B1M2B :=
  let m13 := certPair36 400 false h1 h3
  let m14 := certPair36 400 false h1 h4
  let m15 := certPair36 400 false h1 h5
  let m22 := certPair36 400 true h2 h2
  let m23 := certPair36 400 false h2 h3
  let m24 := certPair36 400 false h2 h4
  let m25 := certPair36 353 false h2 h5
  let m33 := certPair36 400 true h3 h3
  let m34 := certPair36 353 false h3 h4
  { ok := m13.1 && m14.1 && m15.1 && m22.1 && m23.1 && m24.1 && m25.1 && m33.1 && m34.1
    m13 := m13.2, m14 := m14.2, m15 := m15.2, m22 := m22.2, m23 := m23.2
    m24 := m24.2, m25 := m25.2, m33 := m33.2, m34 := m34.2 }

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B1H2D where
  k0 : ℕ × ℕ
  k1 : ℕ × ℕ
  k2 : ℕ × ℕ
  k3 : ℕ × ℕ
  k4 : ℕ × ℕ
  k5 : ℕ × ℕ
  k1_s : ℕ × ℕ
  k2_s : ℕ × ℕ
  k3_s : ℕ × ℕ
  k4_s : ℕ × ℕ
  k5_s : ℕ × ℕ
  k6_s : ℕ × ℕ

def mkB1H2DFrom (cm234 : S2CertMask) (h2o : S2B1H2DOut) : S2B1H2D :=
  { k0 := h2o.k0, k1 := h2o.k1, k2 := h2o.k2, k3 := h2o.k3, k4 := h2o.k4, k5 := h2o.k5
    k1_s := mkPairD 36 cm234 h2o.base.h1, k2_s := mkPairD 36 cm234 h2o.base.h2
    k3_s := mkPairD 36 cm234 h2o.base.h3, k4_s := mkPairD 36 cm234 h2o.base.h4
    k5_s := mkPairD 36 cm234 h2o.base.h5, k6_s := mkPairD 36 cm234 h2o.base.h6 }

def computeBand1_m3AFast (cm400 : S2CertMask) (h2d : S2B1H2D) (d : S2B1H1_400) : S2B1M3A :=
  let k04 := certPairFull 36 cm400 false h2d.k0.1 h2d.k0.2 d.d4.1 d.d4.2
  let k13 := certPairFull 36 cm400 false h2d.k1.1 h2d.k1.2 d.d3.1 d.d3.2
  let k22 := certPairFull 36 cm400 false h2d.k2.1 h2d.k2.2 d.d2.1 d.d2.2
  let k31 := certPairFull 36 cm400 false h2d.k3.1 h2d.k3.2 d.d1.1 d.d1.2
  let k40 := certPairFull 36 cm400 false h2d.k4.1 h2d.k4.2 d.d0.1 d.d0.2
  let k05 := certPairFull 36 cm400 false h2d.k0.1 h2d.k0.2 d.d5.1 d.d5.2
  let k14 := certPairFull 36 cm400 false h2d.k1.1 h2d.k1.2 d.d4.1 d.d4.2
  let k23 := certPairFull 36 cm400 false h2d.k2.1 h2d.k2.2 d.d3.1 d.d3.2
  { ok := k04.1 && k13.1 && k22.1 && k31.1 && k40.1 && k05.1 && k14.1 && k23.1
    k04 := (k04.2.1, k04.2.2.2.1), k13 := (k13.2.1, k13.2.2.2.1)
    k22 := (k22.2.1, k22.2.2.2.1), k31 := (k31.2.1, k31.2.2.2.1)
    k40 := (k40.2.1, k40.2.2.2.1), k05 := (k05.2.1, k05.2.2.2.1)
    k14 := (k14.2.1, k14.2.2.2.1), k23 := (k23.2.1, k23.2.2.2.1) }

def computeBand1_m3BFast (cm400 cm234 : S2CertMask) (m2w234 : ℕ) (h2d : S2B1H2D)
    (d : S2B1H1_400) (r : S2B1H1_rem) : S2B1M3B :=
  let k32 := certPairFull 36 cm400 false h2d.k3.1 h2d.k3.2 d.d2.1 d.d2.2
  let k41 := certPairFull 36 cm400 false h2d.k4.1 h2d.k4.2 d.d1.1 d.d1.2
  let k50 := certPairFull 36 cm400 false h2d.k5.1 h2d.k5.2 d.d0.1 d.d0.2
  let k15 := certPairLo 36 cm234 m2w234 false h2d.k1_s.1 h2d.k1_s.2 r.d5_234.1 r.d5_234.2
  let k24 := certPairLo 36 cm234 m2w234 false h2d.k2_s.1 h2d.k2_s.2 r.d4_234.1 r.d4_234.2
  let k33 := certPairLo 36 cm234 m2w234 false h2d.k3_s.1 h2d.k3_s.2 r.d3_234.1 r.d3_234.2
  let k42 := certPairLo 36 cm234 m2w234 false h2d.k4_s.1 h2d.k4_s.2 r.d2_234.1 r.d2_234.2
  let k51 := certPairLo 36 cm234 m2w234 false h2d.k5_s.1 h2d.k5_s.2 r.d1_234.1 r.d1_234.2
  let k60 := certPairLo 36 cm234 m2w234 false h2d.k6_s.1 h2d.k6_s.2 r.d0_234.1 r.d0_234.2
  { ok := k32.1 && k41.1 && k50.1 && k15.1 && k24.1 && k33.1 && k42.1 && k51.1 && k60.1
    k32 := (k32.2.1, k32.2.2.2.1), k41 := (k41.2.1, k41.2.2.2.1), k50 := (k50.2.1, k50.2.2.2.1)
    k15 := (k15.2, 0), k24 := (k24.2, 0), k33 := (k33.2, 0)
    k42 := (k42.2, 0), k51 := (k51.2, 0), k60 := (k60.2, 0) }

def computeBand1_h3_6Fast (cm234 : S2CertMask) (a : S2B1M3A) (b : S2B1M3B) : Bool × ℕ :=
  let s6a := certAddMask3 cm234 a.k05.2 a.k14.2
  let s6b := certAddMaskR3 cm234 s6a.2 a.k23.2
  let s6c := certAddMaskR3 cm234 s6b.2 b.k32.2
  let s6d := certAddMaskR3 cm234 s6c.2 b.k41.2
  let s6e := certAddMaskR3 cm234 s6d.2 b.k50.2
  let s6f := certAddClean3 cm234 s6e.2 b.k15.1
  let s6g := certAddClean3 cm234 s6f.2 b.k24.1
  let s6h := certAddClean3 cm234 s6g.2 b.k33.1
  let s6i := certAddClean3 cm234 s6h.2 b.k42.1
  let s6j := certAddClean3 cm234 s6i.2 b.k51.1
  let s6k := certAddClean3 cm234 s6j.2 b.k60.1
  (s6a.1 && s6b.1 && s6c.1 && s6d.1 && s6e.1 && s6f.1 && s6g.1 && s6h.1 && s6i.1 && s6j.1 && s6k.1, s6k.2)

structure S2B1H3Out where
  ok : Bool
  h3_4 : ℕ
  h3_5 : ℕ
  h3_6 : ℕ

end BandFastD
end T784G4.Stage2

end
