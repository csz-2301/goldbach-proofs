import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M15Stage1P02

noncomputable section

namespace T784G4.Stage1
namespace BaseSieve128
open Finset T784G4.Stage1.SwarSound
open T784G4.Const (M R B r0 off nRows lenB L1 W1 qSplit wheel nAnchors Q Q56 eps1)
def mkRowPoly128Aux (ones128 mask50 t1 : ℕ) : ℕ :=
  let t2 := laneMulGen ones128 15 15 0 t1 t1 0
  let t3 := laneMulGen ones128 30 15 0 t2 t1 0
  let t4 := laneMulGen ones128 45 15 0 t3 t1 0
  let t5 := laneMulGen ones128 60 15 0 t4 t1 0
  let p1 := ((t1 * MicroAnchor.C1) >>> 16) &&& mask50
  let p2 := ((t2 * MicroAnchor.C2) >>> 32) &&& mask50
  let p3 := ((t3 * MicroAnchor.C3) >>> 48) &&& mask50
  let p4 := ((t4 * MicroAnchor.C4) >>> 64) &&& mask50
  let mask48 := ones128 * (((1 : ℕ) <<< 48) - 1)
  let p5 := ((t5 * MicroAnchor.C5) >>> 80) &&& mask48
  (ones128 <<< 50) + p1 + p2 + p3 + p4 + p5

def mkRowPoly128 (ones128 mask50 : ℕ) : ℕ :=
  mkRowPoly128Aux ones128 mask50 (mkIdx 128 15).1

theorem mkRowPoly128Aux_spec (ones128 mask50 t1 : ℕ)
    (hones : ones128 = word (2 ^ 128) R (fun _ => 1))
    (hm50 : mask50 = word (2 ^ 128) R (fun _ => 2 ^ 50 - 1))
    (ht1 : t1 = word (2 ^ 128) R (fun i => i)) :
    mkRowPoly128Aux ones128 mask50 t1 =
      word (2 ^ 128) R (fun i => MicroAnchor.poly5_50 i) := by
  have ht1_lt : ∀ i < R, i < 2 ^ 15 := fun i hi => hi
  have ht2_lt : ∀ i < R, i * i < 2 ^ 30 := fun i hi => by
    have h1 : i < 2 ^ 15 := hi
    calc i * i < 2 ^ 15 * 2 ^ 15 := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ 30 := by decide
  have ht3_lt : ∀ i < R, i * i * i < 2 ^ 45 := fun i hi => by
    calc i * i * i < 2 ^ 30 * 2 ^ 15 := Nat.mul_lt_mul'' (ht2_lt i hi) hi
      _ = 2 ^ 45 := by decide
  have ht4_lt : ∀ i < R, i * i * i * i < 2 ^ 60 := fun i hi => by
    calc i * i * i * i < 2 ^ 45 * 2 ^ 15 := Nat.mul_lt_mul'' (ht3_lt i hi) hi
      _ = 2 ^ 60 := by decide
  have ht5_lt : ∀ i < R, i * i * i * i * i < 2 ^ 75 := fun i hi => by
    calc i * i * i * i * i < 2 ^ 60 * 2 ^ 15 := Nat.mul_lt_mul'' (ht4_lt i hi) hi
      _ = 2 ^ 75 := by decide
  unfold mkRowPoly128Aux
  let t2 := laneMulGen ones128 15 15 0 t1 t1 0
  let t3 := laneMulGen ones128 30 15 0 t2 t1 0
  let t4 := laneMulGen ones128 45 15 0 t3 t1 0
  let t5 := laneMulGen ones128 60 15 0 t4 t1 0
  let p1 := ((t1 * MicroAnchor.C1) >>> 16) &&& mask50
  let p2 := ((t2 * MicroAnchor.C2) >>> 32) &&& mask50
  let p3 := ((t3 * MicroAnchor.C3) >>> 48) &&& mask50
  let p4 := ((t4 * MicroAnchor.C4) >>> 64) &&& mask50
  let mask48 := ones128 * (((1 : ℕ) <<< 48) - 1)
  let p5 := ((t5 * MicroAnchor.C5) >>> 80) &&& mask48
  change (ones128 <<< 50) + p1 + p2 + p3 + p4 + p5 = word (2 ^ 128) R (fun i => MicroAnchor.poly5_50 i)
  have heq2 : t2 = word (2 ^ 128) R (fun i => i * i) := by
    dsimp only [t2]; rw [hones, ht1]
    exact laneMulGen_sound 128 R 15 15 (by decide) (by decide) (by decide) _ _ ht1_lt ht1_lt
      fun i hi => lt_trans (ht2_lt i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 30 < 128))
  have heq3 : t3 = word (2 ^ 128) R (fun i => i * i * i) := by
    dsimp only [t3]; rw [hones, heq2, ht1]
    exact laneMulGen_sound 128 R 30 15 (by decide) (by decide) (by decide) _ _ ht2_lt ht1_lt
      fun i hi => lt_trans (ht3_lt i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 45 < 128))
  have heq4 : t4 = word (2 ^ 128) R (fun i => i * i * i * i) := by
    dsimp only [t4]; rw [hones, heq3, ht1]
    exact laneMulGen_sound 128 R 45 15 (by decide) (by decide) (by decide) _ _ ht3_lt ht1_lt
      fun i hi => lt_trans (ht4_lt i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 60 < 128))
  have heq5 : t5 = word (2 ^ 128) R (fun i => i * i * i * i * i) := by
    dsimp only [t5]; rw [hones, heq4, ht1]
    exact laneMulGen_sound 128 R 60 15 (by decide) (by decide) (by decide) _ _ ht4_lt ht1_lt
      fun i hi => lt_trans (ht5_lt i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 75 < 128))
  have hc1 : ∀ i < R, i * MicroAnchor.C1 < 2 ^ 66 := fun i hi => by
    have : MicroAnchor.C1 < 2 ^ 51 := by decide
    calc i * MicroAnchor.C1 < 2 ^ 15 * 2 ^ 51 := Nat.mul_lt_mul'' hi this
      _ = 2 ^ 66 := by rw [← pow_add]
  have hc2 : ∀ i < R, i * i * MicroAnchor.C2 < 2 ^ 82 := fun i hi => by
    have : MicroAnchor.C2 < 2 ^ 52 := by decide
    calc i * i * MicroAnchor.C2 < 2 ^ 30 * 2 ^ 52 := Nat.mul_lt_mul'' (ht2_lt i hi) this
      _ = 2 ^ 82 := by rw [← pow_add]
  have hc3 : ∀ i < R, i * i * i * MicroAnchor.C3 < 2 ^ 98 := fun i hi => by
    have : MicroAnchor.C3 < 2 ^ 53 := by decide
    calc i * i * i * MicroAnchor.C3 < 2 ^ 45 * 2 ^ 53 := Nat.mul_lt_mul'' (ht3_lt i hi) this
      _ = 2 ^ 98 := by rw [← pow_add]
  have hc4 : ∀ i < R, i * i * i * i * MicroAnchor.C4 < 2 ^ 114 := fun i hi => by
    have : MicroAnchor.C4 < 2 ^ 54 := by decide
    calc i * i * i * i * MicroAnchor.C4 < 2 ^ 60 * 2 ^ 54 := Nat.mul_lt_mul'' (ht4_lt i hi) this
      _ = 2 ^ 114 := by rw [← pow_add]
  have hc5 : ∀ i < R, i * i * i * i * i * MicroAnchor.C5 < 2 ^ 128 := fun i hi => by
    have : MicroAnchor.C5 < 2 ^ 53 := by decide
    calc i * i * i * i * i * MicroAnchor.C5 < 2 ^ 75 * 2 ^ 53 := Nat.mul_lt_mul'' (ht5_lt i hi) this
      _ = 2 ^ 128 := by rw [← pow_add]
  have hp1 : p1 = word (2 ^ 128) R (fun i => ((i * MicroAnchor.C1) >>> 16) % 2 ^ 50) := by
    dsimp only [p1]; rw [ht1, hm50, word_mul_right, word_shr_mask (by decide) (by decide) _ (fun i hi => lt_trans (hc1 i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 66 < 128)))]
  have hp2 : p2 = word (2 ^ 128) R (fun i => ((i * i * MicroAnchor.C2) >>> 32) % 2 ^ 50) := by
    dsimp only [p2]; rw [heq2, hm50, word_mul_right, word_shr_mask (by decide) (by decide) _ (fun i hi => lt_trans (hc2 i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 82 < 128)))]
  have hp3 : p3 = word (2 ^ 128) R (fun i => ((i * i * i * MicroAnchor.C3) >>> 48) % 2 ^ 50) := by
    dsimp only [p3]; rw [heq3, hm50, word_mul_right, word_shr_mask (by decide) (by decide) _ (fun i hi => lt_trans (hc3 i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 98 < 128)))]
  have hp4 : p4 = word (2 ^ 128) R (fun i => ((i * i * i * i * MicroAnchor.C4) >>> 64) % 2 ^ 50) := by
    dsimp only [p4]; rw [heq4, hm50, word_mul_right, word_shr_mask (by decide) (by decide) _ (fun i hi => lt_trans (hc4 i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 114 < 128)))]
  have hm48 : mask48 = word (2 ^ 128) R (fun _ => 2 ^ 48 - 1) := by
    dsimp only [mask48]; rw [hones, word_const_mul]; exact word_congr fun _ _ => by rw [Nat.shiftLeft_eq, one_mul]
  have hp5 : p5 = word (2 ^ 128) R (fun i => ((i * i * i * i * i * MicroAnchor.C5) >>> 80) % 2 ^ 48) := by
    dsimp only [p5]; rw [heq5, hm48, word_mul_right, word_shr_mask (by decide) (by decide) _ hc5]
  rw [hones, hp1, hp2, hp3, hp4, hp5, word_shl_const, word_add, word_add, word_add, word_add, word_add]
  refine word_congr fun i hi => ?_
  have hm1 : (i * MicroAnchor.C1) >>> 16 < 2 ^ 50 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hc1 i hi)
  have hm2 : (i * i * MicroAnchor.C2) >>> 32 < 2 ^ 50 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hc2 i hi)
  have hm3 : (i * i * i * MicroAnchor.C3) >>> 48 < 2 ^ 50 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hc3 i hi)
  have hm4 : (i * i * i * i * MicroAnchor.C4) >>> 64 < 2 ^ 50 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hc4 i hi)
  have hm5 : (i * i * i * i * i * MicroAnchor.C5) >>> 80 < 2 ^ 48 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hc5 i hi)
  rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3,
    Nat.mod_eq_of_lt hm4, Nat.mod_eq_of_lt hm5]
  unfold MicroAnchor.poly5_50; dsimp only
  have h4eq : i * i * (i * i) = i * i * i * i := by ring
  rw [h4eq]

theorem mkRowPoly128_spec :
    mkRowPoly128 (repPow 128 1 15) (repPow 128 1 15 * (((1 : ℕ) <<< 50) - 1)) =
      word (2 ^ 128) R (fun i => MicroAnchor.poly5_50 i) := by
  have hones : repPow 128 1 15 = word (2 ^ 128) R (fun _ => 1) :=
    repPow_eq_word 128 1 15 (Nat.one_lt_two_pow (by decide))
  have hm50 : repPow 128 1 15 * (((1 : ℕ) <<< 50) - 1) = word (2 ^ 128) R (fun _ => 2 ^ 50 - 1) := by
    rw [hones, word_const_mul]; exact word_congr fun _ _ => by rw [Nat.shiftLeft_eq, one_mul]
  unfold mkRowPoly128
  exact mkRowPoly128Aux_spec _ _ _ hones hm50 (mkIdx_spec 128 15 (by decide)).1

def mkD48Aux (ones48 t1 : ℕ) : ℕ :=
  let t2 := laneMulGen ones48 15 15 0 t1 t1 0
  let m20 := ones48 * (((1 : ℕ) <<< 20) - 1)
  let m16 := ones48 * (((1 : ℕ) <<< 16) - 1)
  let term2 := ((t2 >>> 10) &&& m20) * MicroAnchor.D2
  (((t1 * MicroAnchor.D1 - term2 + (ones48 <<< 23)) >>> 24) &&& m16)

def mkD48 (ones48 : ℕ) : ℕ :=
  mkD48Aux ones48 (mkIdx 48 15).1

theorem mkD48Aux_spec (ones48 t1 : ℕ)
    (hones : ones48 = word (2 ^ 48) R (fun _ => 1))
    (ht1 : t1 = word (2 ^ 48) R (fun i => i)) :
    mkD48Aux ones48 t1 = word (2 ^ 48) R (fun i => MicroAnchor.polyD23 i) := by
  have ht1_lt : ∀ i < R, i < 2 ^ 15 := fun i hi => hi
  have ht2_lt : ∀ i < R, i * i < 2 ^ 30 := fun i hi => by
    calc i * i < 2 ^ 15 * 2 ^ 15 := Nat.mul_lt_mul'' hi hi
      _ = 2 ^ 30 := by decide
  unfold mkD48Aux; rw [hones, ht1]
  have heq2 : laneMulGen (word (2 ^ 48) R fun _ => 1) 15 15 0 (word (2 ^ 48) R fun i => i) (word (2 ^ 48) R fun i => i) 0 =
      word (2 ^ 48) R (fun i => i * i) :=
    laneMulGen_sound 48 R 15 15 (by decide) (by decide) (by decide) _ _ ht1_lt ht1_lt
      fun i hi => lt_trans (ht2_lt i hi) (by decide)
  dsimp only; rw [heq2, word_const_mul, word_const_mul]
  rw [show word (2 ^ 48) R (fun _ => ((1 : ℕ) <<< 20) - 1) = word (2 ^ 48) R (fun _ => 2 ^ 20 - 1) from word_congr fun _ _ => by decide,
    show word (2 ^ 48) R (fun _ => ((1 : ℕ) <<< 16) - 1) = word (2 ^ 48) R (fun _ => 2 ^ 16 - 1) from word_congr fun _ _ => by decide,
    word_shr_mask (by decide) (by decide) _ (fun i hi => lt_trans (ht2_lt i hi) (by decide))]
  have h20 : ∀ i < R, ((i * i) >>> 10) % 2 ^ 20 = (i * i) >>> 10 := fun i hi => by
    apply Nat.mod_eq_of_lt; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by exact ht2_lt i hi)
  rw [word_congr h20, word_mul_right, word_mul_right,
    word_sub (2 ^ 48) R _ _ (fun i hi => MicroAnchor.polyD23_sub_le i hi),
    word_shl_const, word_add]
  have hbd : ∀ i < R, i * MicroAnchor.D1 - ((i * i) >>> 10) * MicroAnchor.D2 + ((1 : ℕ) <<< 23) < 2 ^ 48 := fun i hi => by
    have : i * MicroAnchor.D1 < 2 ^ 41 := by
      have hD : MicroAnchor.D1 < 2 ^ 26 := by decide
      calc i * MicroAnchor.D1 < 2 ^ 15 * 2 ^ 26 := Nat.mul_lt_mul'' hi hD
        _ = 2 ^ 41 := by decide
    omega
  rw [word_shr_mask (by decide) (by decide) _ hbd]
  refine word_congr fun i hi => ?_
  have hlt := MicroAnchor.polyD23_lt i hi
  exact Nat.mod_eq_of_lt hlt

theorem mkD48_spec :
    mkD48 (repPow 48 1 15) = word (2 ^ 48) R (fun i => MicroAnchor.polyD23 i) := by
  unfold mkD48
  exact mkD48Aux_spec _ _ (repPow_eq_word 48 1 15 (by decide)) (mkIdx_spec 48 15 (by decide)).1

def compactMaskFast (Wout W D k : ℕ) : ℕ :=
  let stride := W * ((1 : ℕ) <<< (k + 1))
  let width := Wout * ((1 : ℕ) <<< k)
  let pat := ((1 : ℕ) <<< width) - 1
  repPow stride pat (D - 1 - k)

def compactMasksFast (Wout W D : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 => compactMaskFast Wout W D (D - (rem + 1)) :: compactMasksFast Wout W D rem

def compactLoop (Wout W : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], x => x
  | k, m :: ms, x =>
      let lo := x &&& m
      let hi := (x >>> (W * ((1 : ℕ) <<< k))) &&& m
      compactLoop Wout W (k + 1) ms (lo ||| (hi <<< (Wout * ((1 : ℕ) <<< k))))

theorem compactLoop_aux (Wout W D : ℕ) (hWout : 0 < Wout) (hWle : Wout ≤ W) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ D, f i < 2 ^ Wout) :
    ∀ (rem k : ℕ), k + rem = D →
      compactLoop Wout W k (compactMasksFast Wout W D rem)
        (word (2 ^ (W * 2 ^ k)) (2 ^ rem)
          (fun g => word (2 ^ Wout) (2 ^ k) (fun j => f (g * 2 ^ k + j)))) =
      word (2 ^ Wout) (2 ^ D) f
  | 0, k, hk => by
    subst hk; simp [compactMasksFast, compactLoop, word]
  | rem + 1, k, hk => by
    have hk_eq : D - (rem + 1) = k := by omega
    have hrem_eq : D - 1 - k = rem := by omega
    simp only [compactMasksFast, hk_eq, compactLoop, compactMaskFast, hrem_eq]
    have hshk : (1 : ℕ) <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have hshk1 : (1 : ℕ) <<< (k + 1) = 2 ^ (k + 1) := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hshk, hshk1]
    set S := W * 2 ^ k
    set S2 := W * 2 ^ (k + 1)
    set U := Wout * 2 ^ k
    have hS2 : S2 = 2 * S := by dsimp [S2, S]; rw [pow_succ]; ring
    have hUS : U ≤ S := Nat.mul_le_mul_right (2 ^ k) hWle
    have hSpos : 0 < S := Nat.mul_pos (lt_of_lt_of_le hWout hWle) (Nat.two_pow_pos k)
    have hS2pos : 0 < S2 := by omega
    have hpat_lt : ((1 : ℕ) <<< U) - 1 < 2 ^ S2 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos U) Nat.zero_lt_one)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hm_eq : repPow S2 (((1 : ℕ) <<< U) - 1) rem =
        word (2 ^ S2) (2 ^ rem) (fun _ => 2 ^ U - 1) := by
      rw [repPow_eq_word S2 _ rem hpat_lt, Nat.shiftLeft_eq, one_mul]
    let blk (g : ℕ) : ℕ := word (2 ^ Wout) (2 ^ k) (fun j => f (g * 2 ^ k + j))
    have hblk_lt : ∀ g < 2 ^ (rem + 1), blk g < 2 ^ U := fun g hg => by
      dsimp [blk, U]
      exact word_lt Wout (2 ^ k) _ fun j hj => hf _ (by
        have h1 : g * 2 ^ k + j < (g + 1) * 2 ^ k := by rw [Nat.add_mul, one_mul]; omega
        have h2 : (g + 1) * 2 ^ k ≤ 2 ^ (rem + 1) * 2 ^ k := Nat.mul_le_mul_right _ hg
        have h3 : 2 ^ (rem + 1) * 2 ^ k = 2 ^ D := by rw [← pow_add, show rem + 1 + k = D by omega]
        omega)
    have hblk_ltS : ∀ g < 2 ^ (rem + 1), blk g < 2 ^ S := fun g hg =>
      lt_of_lt_of_le (hblk_lt g hg) (Nat.pow_le_pow_right (by decide : 0 < 2) hUS)
    have hrepack : word (2 ^ S) (2 ^ (rem + 1)) blk =
        word (2 ^ S2) (2 ^ rem) (fun g => blk (2 * g) + blk (2 * g + 1) * 2 ^ S) := by
      have h2rem : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [pow_succ]; ring
      rw [h2rem, word_repack S 2 (2 ^ rem) blk, show S * 2 = S2 by omega]
      refine word_congr fun g _ => by
        simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one, add_zero]
    have hpair_lt : ∀ g < 2 ^ rem, blk (2 * g) + blk (2 * g + 1) * 2 ^ S < 2 ^ S2 := fun g hg => by
      have h0 := hblk_ltS (2 * g) (by rw [pow_succ]; omega)
      have h1 := hblk_ltS (2 * g + 1) (by rw [pow_succ]; omega)
      have hpow : 2 ^ S2 = 2 ^ S * 2 ^ S := by rw [hS2, two_mul, pow_add]
      nlinarith only [h0, h1, hpow]
    have hlo : word (2 ^ S) (2 ^ (rem + 1)) blk &&& word (2 ^ S2) (2 ^ rem) (fun _ => 2 ^ U - 1) =
        word (2 ^ S2) (2 ^ rem) (fun g => blk (2 * g)) := by
      rw [hrepack, word_and hS2pos _ _ hpair_lt (fun _ _ => by rw [Nat.shiftLeft_eq, one_mul] at hpat_lt; exact hpat_lt)]
      refine word_congr fun g hg => ?_
      rw [Nat.and_two_pow_sub_one_eq_mod]
      have h0 := hblk_lt (2 * g) (by rw [pow_succ]; omega)
      have hdiv : 2 ^ S = 2 ^ U * 2 ^ (S - U) := by rw [← pow_add, Nat.add_sub_cancel' hUS]
      rw [hdiv, show blk (2 * g + 1) * (2 ^ U * 2 ^ (S - U)) = 2 ^ U * (blk (2 * g + 1) * 2 ^ (S - U)) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hhi : (word (2 ^ S) (2 ^ (rem + 1)) blk >>> S) &&& word (2 ^ S2) (2 ^ rem) (fun _ => 2 ^ U - 1) =
        word (2 ^ S2) (2 ^ rem) (fun g => blk (2 * g + 1)) := by
      rw [hrepack, word_shr_mask hS2pos (by omega) _ hpair_lt]
      refine word_congr fun g hg => ?_
      have h0 := hblk_ltS (2 * g) (by rw [pow_succ]; omega)
      have h1 := hblk_lt (2 * g + 1) (by rw [pow_succ]; omega)
      rw [Nat.shiftRight_eq_div_pow, mul_comm (blk (2 * g + 1)),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos S), Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt h1]
    have hmerge : word (2 ^ S2) (2 ^ rem) (fun g => blk (2 * g)) |||
        (word (2 ^ S2) (2 ^ rem) (fun g => blk (2 * g + 1)) <<< U) =
        word (2 ^ S2) (2 ^ rem) (fun g => word (2 ^ Wout) (2 ^ (k + 1)) (fun j => f (g * 2 ^ (k + 1) + j))) := by
      rw [word_shl_const]
      have hlt0 : ∀ g < 2 ^ rem, blk (2 * g) < 2 ^ S2 := fun g hg =>
        lt_of_lt_of_le (hblk_lt (2 * g) (by rw [pow_succ]; omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hlt1 : ∀ g < 2 ^ rem, blk (2 * g + 1) <<< U < 2 ^ S2 := fun g hg => by
        rw [Nat.shiftLeft_eq]
        have h1 := hblk_lt (2 * g + 1) (by rw [pow_succ]; omega)
        have hpow : 2 ^ U * 2 ^ U ≤ 2 ^ S2 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        nlinarith only [h1, hpow]
      rw [word_or hS2pos _ _ hlt0 hlt1]
      refine word_congr fun g hg => ?_
      have h0 := hblk_lt (2 * g) (by rw [pow_succ]; omega)
      rw [or_shiftLeft_eq_add h0, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega,
        word_split (2 ^ Wout) (2 ^ k) (2 ^ k), show (2 ^ Wout) ^ (2 ^ k) = 2 ^ U by rw [← pow_mul]]
      have hleft : blk (2 * g) = word (2 ^ Wout) (2 ^ k) (fun j => f (g * (2 ^ k + 2 ^ k) + j)) := by
        dsimp only [blk]; refine word_congr fun j _ => congrArg f (by ring)
      have hright : blk (2 * g + 1) = word (2 ^ Wout) (2 ^ k) (fun j => f (g * (2 ^ k + 2 ^ k) + (2 ^ k + j))) := by
        dsimp only [blk]; refine word_congr fun j _ => congrArg f (by ring)
      rw [hleft, hright]
    rw [hm_eq, hlo, hhi, hmerge]
    exact compactLoop_aux Wout W D hWout hWle f hf rem (k + 1) (by omega)

theorem compactLoop_spec (Wout W D : ℕ) (hWout : 0 < Wout) (hWle : Wout ≤ W) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ D, f i < 2 ^ Wout) :
    compactLoop Wout W 0 (compactMasksFast Wout W D D) (word (2 ^ W) (2 ^ D) f) =
      word (2 ^ Wout) (2 ^ D) f := by
  have h := compactLoop_aux Wout W D hWout hWle f hf D 0 (by omega)
  simp only [pow_zero, mul_one, word, Finset.sum_range_one] at h
  exact h

def patMulOdd64Go (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | u + 1, acc =>
      let acc' := if (2 * u + 1) % p == 0 then acc ||| ((1 : ℕ) <<< u) else acc
      patMulOdd64Go p u acc'

def patMulOdd64 (p : ℕ) : ℕ := patMulOdd64Go p (64 + p) 0

theorem patMulOdd64Go_testBit (p : ℕ) : ∀ (n acc u : ℕ),
    (patMulOdd64Go p n acc).testBit u =
      (acc.testBit u || (decide (u < n) && decide ((2 * u + 1) % p = 0)))
  | 0, acc, u => by simp [patMulOdd64Go]
  | n + 1, acc, u => by
    dsimp only [patMulOdd64Go]
    rw [patMulOdd64Go_testBit p n]
    by_cases hdiv : (2 * n + 1) % p = 0
    · simp only [hdiv, beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft,
        ge_iff_le]
      by_cases hu : u = n
      · subst hu; simp [hdiv]
      · have hne : (decide (n ≤ u) && (1 : ℕ).testBit (u - n)) = false := by
          by_cases hle : n ≤ u
          · have hpos : u - n ≠ 0 := by omega
            simp [hle, show (1 : ℕ).testBit (u - n) = false from by
              cases h : u - n with
              | zero => exact absurd h hpos
              | succ m => exact Nat.testBit_lt_two_pow (by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega)]
          · simp [hle]
        rw [hne, Bool.or_false]
        congr 1; by_cases hlt : u < n <;> simp [hlt, show u < n + 1 ↔ u < n by omega]
    · simp only [show ((2 * n + 1) % p == 0) = false from beq_false_of_ne hdiv,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u = n
      · subst hu; simp [hdiv]
      · congr 1; by_cases hlt : u < n <;> simp [hlt, show u < n + 1 ↔ u < n by omega]

theorem patMulOdd64_testBit (p u : ℕ) :
    (patMulOdd64 p).testBit u = (decide (u < 64 + p) && decide ((2 * u + 1) % p = 0)) := by
  unfold patMulOdd64; rw [patMulOdd64Go_testBit, Nat.zero_testBit, Bool.false_or]

theorem patMulOdd64Go_lt (p : ℕ) : ∀ (n acc : ℕ), acc < 2 ^ 128 → n ≤ 128 → patMulOdd64Go p n acc < 2 ^ 128
  | 0, acc, hacc, _ => hacc
  | u + 1, acc, hacc, hu => by
    dsimp only [patMulOdd64Go]
    apply patMulOdd64Go_lt p u _ _ (by omega)
    split_ifs
    · refine Nat.or_lt_two_pow hacc ?_
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    · exact hacc

theorem patMulOdd64_lt (p : ℕ) (hp : p ≤ 37) : patMulOdd64 p < 2 ^ 128 :=
  patMulOdd64Go_lt p (64 + p) 0 (Nat.two_pow_pos 128) (by omega)

def rem128 (mask32 v p m : ℕ) : ℕ :=
  v - p * (((v * m) >>> 35) &&& mask32)

theorem magic35_div_eq {v p m vmax : ℕ} (hp : 0 < p) (hv : v ≤ vmax)
    (hlo : 2 ^ 35 ≤ p * m) (hhi : (p * m - 2 ^ 35) * vmax < 2 ^ 35) :
    (v * m) >>> 35 = v / p := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : (v / p) * 2 ^ 35 ≤ v * m := by
    calc (v / p) * 2 ^ 35 ≤ (v / p) * (p * m) := Nat.mul_le_mul_left _ hlo
      _ = ((v / p) * p) * m := by ring
      _ ≤ v * m := Nat.mul_le_mul_right m (Nat.div_mul_le_self v p)
  have hge : v / p ≤ (v * m) / 2 ^ 35 := (Nat.le_div_iff_mul_le (by decide)).mpr h1
  have hlt : (v * m) / 2 ^ 35 < v / p + 1 := by
    by_contra h
    have hq : v / p + 1 ≤ (v * m) / 2 ^ 35 := by omega
    have hqp : v + 1 ≤ (v / p + 1) * p := by
      have := Nat.div_add_mod v p; have := Nat.mod_lt v hp; nlinarith
    have hlhs : (v + 1) * 2 ^ 35 ≤ v * (p * m) := by
      calc (v + 1) * 2 ^ 35 ≤ ((v / p + 1) * p) * 2 ^ 35 := Nat.mul_le_mul_right _ hqp
        _ = ((v / p + 1) * 2 ^ 35) * p := by ring
        _ ≤ (((v * m) / 2 ^ 35) * 2 ^ 35) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ hq)
        _ ≤ (v * m) * p := Nat.mul_le_mul_right p (Nat.div_mul_le_self _ _)
        _ = v * (p * m) := by ring
    have hrhs : v * (p * m) < (v + 1) * 2 ^ 35 := by
      have hsub : v * (p * m) = v * 2 ^ 35 + v * (p * m - 2 ^ 35) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hlo]
      have hmul : v * (p * m - 2 ^ 35) < 2 ^ 35 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hv) (by rw [mul_comm]; exact hhi)
      rw [hsub, Nat.add_mul, one_mul]; omega
    omega
  omega

theorem rem128_spec {p m vmax : ℕ} (hp : 0 < p) (hlo : 2 ^ 35 ≤ p * m)
    (hhi : (p * m - 2 ^ 35) * vmax < 2 ^ 35) (hvm : vmax * m < 2 ^ 67)
    (vf : ℕ → ℕ) (hvf : ∀ i < R, vf i ≤ vmax) :
    rem128 (word (2 ^ 128) R (fun _ => 2 ^ 32 - 1)) (word (2 ^ 128) R vf) p m =
      word (2 ^ 128) R (fun i => vf i % p) := by
  unfold rem128
  have hvf_lt : ∀ i < R, vf i * m < 2 ^ 128 := fun i hi =>
    lt_trans (Nat.mul_le_mul_right m (hvf i hi) |>.trans_lt hvm)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 67 < 128))
  rw [word_mul_right, word_shr_mask (by decide) (by decide) _ hvf_lt]
  have hdiv : ∀ i < R, ((vf i * m) >>> 35) % 2 ^ 32 = vf i / p := fun i hi => by
    have hlt32 : (vf i * m) >>> 35 < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (lt_of_le_of_lt (Nat.mul_le_mul_right m (hvf i hi)) hvm)
    rw [Nat.mod_eq_of_lt hlt32]
    exact magic35_div_eq hp (hvf i hi) hlo hhi
  rw [word_congr hdiv, word_mul_left,
    word_sub (2 ^ 128) R vf _ (fun i _ => Nat.mul_div_le (vf i) p)]
  refine word_congr fun i _ => by have := Nat.div_add_mod (vf i) p; omega

def copOdd128 (ones mask32 add63 v p m cShift : ℕ) : ℕ :=
  ((rem128 mask32 (v + ones * cShift) p m + add63) >>> 6) &&& ones

theorem copOdd128_spec {p m vmax : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp37 : p ≤ 37)
    (hlo : 2 ^ 35 ≤ p * m) (hhi : (p * m - 2 ^ 35) * (vmax + (p + 1) / 2) < 2 ^ 35)
    (hvm : (vmax + (p + 1) / 2) * m < 2 ^ 67)
    (vf : ℕ → ℕ) (hvf : ∀ i < R, vf i ≤ vmax) :
    copOdd128 (word (2 ^ 128) R (fun _ => 1)) (word (2 ^ 128) R (fun _ => 2 ^ 32 - 1))
      (word (2 ^ 128) R (fun _ => 63)) (word (2 ^ 128) R vf) p m ((p + 1) / 2) =
      word (2 ^ 128) R (fun i => if (2 * vf i + 1).Coprime p then 1 else 0) := by
  unfold copOdd128
  have hlt128 : ∀ i < R, (vf i + (p + 1) / 2) % p + 63 < 2 ^ 128 := fun i _ =>
    lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right (Nat.mod_lt _ hp.pos) 63) (by omega : p + 63 < 2 ^ 7))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 7 ≤ 128))
  rw [word_const_mul, word_add,
    rem128_spec hp.pos hlo hhi hvm (fun i => vf i + (p + 1) / 2) (fun i hi => Nat.add_le_add_right (hvf i hi) _),
    word_add, show word (2 ^ 128) R (fun _ => 1) = word (2 ^ 128) R (fun _ => 2 ^ 1 - 1) from word_congr fun _ _ => rfl,
    word_shr_mask (by decide) (by decide) _ hlt128]
  refine word_congr fun i _ => ?_
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; exact h
  simp only [odd_coprime_iff (vf i) p hp hp2]
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hlt : (vf i + (p + 1) / 2) % p < 64 := lt_of_lt_of_le (Nat.mod_lt _ hp.pos) (by omega)
  have h0iff : (vf i + (p + 1) / 2) % p = 0 ↔ vf i % p = (p - 1) / 2 := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hmod := Nat.mod_lt (vf i) hp.pos
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (p + 1) / 2 < p)]
    constructor
    · intro h; have hlt2p : vf i % p + (p + 1) / 2 < 2 * p := by omega
      have hdiv : p ∣ vf i % p + (p + 1) / 2 := Nat.dvd_of_mod_eq_zero h
      rcases hdiv with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hq; omega
      have hq_lt : q < 2 := by nlinarith only [hq, hlt2p, hp3]
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq; omega
    · intro h; rw [h, show (p - 1) / 2 + (p + 1) / 2 = p by omega, Nat.mod_self]
  by_cases h0 : (vf i + (p + 1) / 2) % p = 0
  · rw [h0, show vf i % p = (p - 1) / 2 from h0iff.mp h0]; simp
  · have hne : vf i % p ≠ (p - 1) / 2 := fun heq => h0 (h0iff.mpr heq)
    rw [ite_eq_left hne]
    have hq : ((vf i + (p + 1) / 2) % p + 63) / 64 = 1 := by omega
    rw [hq]

def stepBarrel128 (ones k r x : ℕ) : ℕ :=
  let b := (r >>> k) &&& ones
  let sel := (b <<< 128) - b
  x ^^^ ((x ^^^ (x >>> ((1 : ℕ) <<< k))) &&& sel)

def shiftByRem128 (ones : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, r, x => shiftByRem128 ones k r (stepBarrel128 ones k r x)

theorem stepBarrel128_testBit (k : ℕ) (hk : k < 6) (rf : ℕ → ℕ) (hrf : ∀ i < R, rf i < 2 ^ 128)
    (x : ℕ) (i b : ℕ) (hi : i < R) (hb : b < 128) :
    (stepBarrel128 (word (2 ^ 128) R (fun _ => 1)) k (word (2 ^ 128) R rf) x).testBit (128 * i + b) =
      x.testBit (128 * i + b + if (rf i).testBit k then 2 ^ k else 0) := by
  unfold stepBarrel128; dsimp only
  have hbit : (word (2 ^ 128) R rf >>> k) &&& word (2 ^ 128) R (fun _ => 1) =
      word (2 ^ 128) R (fun j => if (rf j).testBit k then 1 else 0) := by
    rw [show word (2 ^ 128) R (fun _ => 1) = word (2 ^ 128) R (fun _ => 2 ^ 1 - 1) from word_congr fun _ _ => rfl,
      word_shr_mask (by decide) (by omega) rf hrf]
    refine word_congr fun j _ => ?_
    rw [pow_one]; exact testBit_eq_mod_two (rf j) k
  have hsel : ((word (2 ^ 128) R (fun j => if (rf j).testBit k then 1 else 0) <<< 128) -
      word (2 ^ 128) R (fun j => if (rf j).testBit k then 1 else 0)) =
      word (2 ^ 128) R (fun j => if (rf j).testBit k then 2 ^ 128 - 1 else 0) := by
    rw [word_shl_const, word_sub (2 ^ 128) R _ _ (fun j _ => by
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
      · exact Nat.zero_le _)]
    refine word_congr fun j _ => by
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]
      · rfl
  rw [hbit, hsel, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.shiftLeft_eq, one_mul,
    word_testBit (fun j => if (rf j).testBit k then 2 ^ 128 - 1 else 0)
      (fun j _ => by split_ifs; exact Nat.sub_lt (Nat.two_pow_pos 128) Nat.zero_lt_one; exact Nat.two_pow_pos 128) hi hb]
  cases h : (rf i).testBit k
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.and_false, Bool.xor_false, add_zero]
  · simp only [↓reduceIte, Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.and_true, Nat.add_comm (2 ^ k)]
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem shiftByRem128_testBit (rf : ℕ → ℕ) (hrf : ∀ i < R, rf i < 2 ^ 128) :
    ∀ (k : ℕ), k ≤ 6 → ∀ (x i b : ℕ), i < R → b + (2 ^ k - 1) < 128 →
      (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) k (word (2 ^ 128) R rf) x).testBit (128 * i + b) =
        x.testBit (128 * i + b + rf i % 2 ^ k)
  | 0, _, x, i, b, _, _ => by simp [shiftByRem128, Nat.mod_one]
  | k + 1, hk, x, i, b, hi, hb => by
    dsimp only [shiftByRem128]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    rw [shiftByRem128_testBit rf hrf k (by omega) _ i b hi (by omega)]
    have hb' : b + rf i % 2 ^ k < 128 := by
      have := Nat.mod_lt (rf i) (Nat.two_pow_pos k); omega
    rw [show 128 * i + b + rf i % 2 ^ k = 128 * i + (b + rf i % 2 ^ k) by omega,
      stepBarrel128_testBit k (by omega) rf hrf x i (b + rf i % 2 ^ k) hi hb']
    apply congrArg x.testBit
    have hmod_step : rf i % 2 ^ (k + 1) = rf i % 2 ^ k + if (rf i).testBit k then 2 ^ k else 0 := by
      rw [Nat.mod_pow_succ, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (rf i / 2 ^ k) with h | h <;> simp [h]
    omega

def stepShl128 (ones k w x : ℕ) : ℕ :=
  let b := (w >>> k) &&& ones
  let sel := (b <<< 128) - b
  x ^^^ ((x ^^^ (x <<< ((1 : ℕ) <<< k))) &&& sel)

def shlPow128 (ones : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => shlPow128 ones k w (stepShl128 ones k w x)

def widthMask64_128 (ones w : ℕ) : ℕ := shlPow128 ones 7 w ones - ones

theorem stepShl128_word (k : ℕ) (hk : k ≤ 6) (wf xf : ℕ → ℕ)
    (hwf : ∀ i < R, wf i < 2 ^ 128) (hxf : ∀ i < R, xf i < 2 ^ (128 - 2 ^ k)) :
    stepShl128 (word (2 ^ 128) R (fun _ => 1)) k (word (2 ^ 128) R wf) (word (2 ^ 128) R xf) =
      word (2 ^ 128) R (fun i => if (wf i).testBit k then xf i * 2 ^ (2 ^ k) else xf i) := by
  unfold stepShl128; dsimp only
  have hbit : (word (2 ^ 128) R wf >>> k) &&& word (2 ^ 128) R (fun _ => 1) =
      word (2 ^ 128) R (fun i => if (wf i).testBit k then 1 else 0) := by
    rw [show word (2 ^ 128) R (fun _ => 1) = word (2 ^ 128) R (fun _ => 2 ^ 1 - 1) from word_congr fun _ _ => rfl,
      word_shr_mask (by decide) (by omega) wf hwf]
    refine word_congr fun i _ => ?_
    rw [pow_one]; exact testBit_eq_mod_two (wf i) k
  have hsel : ((word (2 ^ 128) R (fun i => if (wf i).testBit k then 1 else 0) <<< 128) -
      word (2 ^ 128) R (fun i => if (wf i).testBit k then 1 else 0)) =
      word (2 ^ 128) R (fun i => if (wf i).testBit k then 2 ^ 128 - 1 else 0) := by
    rw [word_shl_const, word_sub (2 ^ 128) R _ _ (fun i _ => by
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
      · exact Nat.zero_le _)]
    refine word_congr fun i _ => by
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]
      · rfl
  have hshl_lt : ∀ i < R, xf i <<< (2 ^ k) < 2 ^ 128 := fun i hi => by
    rw [Nat.shiftLeft_eq]
    have hk128 : 2 ^ k ≤ 128 := by
      have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega
    calc xf i * 2 ^ (2 ^ k) < 2 ^ (128 - 2 ^ k) * 2 ^ (2 ^ k) :=
        Nat.mul_lt_mul_of_pos_right (hxf i hi) (Nat.two_pow_pos _)
      _ = 2 ^ 128 := by rw [← pow_add, Nat.sub_add_cancel hk128]
  have hxf128 : ∀ i < R, xf i < 2 ^ 128 := fun i hi =>
    lt_of_lt_of_le (hxf i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  have hsel_lt : ∀ i < R, (if (wf i).testBit k then 2 ^ 128 - 1 else 0) < 2 ^ 128 := fun i _ => by
    split_ifs
    · exact Nat.sub_lt (Nat.two_pow_pos 128) Nat.zero_lt_one
    · exact Nat.two_pow_pos 128
  rw [hbit, hsel, Nat.shiftLeft_eq 1 k, one_mul, word_shl_const,
    word_xor (by decide) xf _ hxf128 hshl_lt,
    word_and (by decide) _ _ (fun i hi => Nat.xor_lt_two_pow (hxf128 i hi) (hshl_lt i hi)) hsel_lt,
    word_xor (by decide) xf _ hxf128 (fun i hi => Nat.and_lt_two_pow _ (hsel_lt i hi))]
  refine word_congr fun i hi => ?_
  cases h : (wf i).testBit k
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.and_zero, Nat.xor_zero]
  · simp only [↓reduceIte]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (hxf128 i hi) (hshl_lt i hi)),
      ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.shiftLeft_eq]

theorem lt_2p128_of_le_64 {x : ℕ} (hx : x ≤ 64) : x < 2 ^ 128 :=
  lt_of_le_of_lt hx (by decide +kernel)

theorem shlPow128_zero (ones w x : ℕ) : shlPow128 ones 0 w x = x := rfl

theorem shlPow128_succ (ones k w x : ℕ) :
    shlPow128 ones (k + 1) w x = shlPow128 ones k w (stepShl128 ones k w x) := rfl

theorem shlPow128_aux (wf : ℕ → ℕ) (hwf : ∀ i < R, wf i ≤ 64)
    (k : ℕ) (hk : k ≤ 6) (acc : ℕ → ℕ)
    (hacc : ∀ i < R, acc i = 2 ^ (wf i - wf i % 2 ^ k)) :
    shlPow128 (word (2 ^ 128) R (fun _ => 1)) k (word (2 ^ 128) R wf) (word (2 ^ 128) R acc) =
      word (2 ^ 128) R (fun i => 2 ^ wf i) := by
  induction k generalizing acc with
  | zero =>
    rw [shlPow128_zero]
    exact word_congr fun i hi => by rw [hacc i hi, pow_zero, Nat.mod_one, Nat.sub_zero]
  | succ k ih =>
    rw [shlPow128_succ]
    have hwf128 : ∀ i < R, wf i < 2 ^ 128 := fun i hi => lt_2p128_of_le_64 (hwf i hi)
    have hacc_lt : ∀ i < R, acc i < 2 ^ (128 - 2 ^ k) := fun i hi => by
      rw [hacc i hi]
      have hle64 : wf i - wf i % 2 ^ (k + 1) ≤ 64 := (Nat.sub_le _ _).trans (hwf i hi)
      have h2k : 2 ^ k ≤ 32 :=
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_succ_le_succ hk)).trans (Nat.le_refl 32)
      have h96 : 96 ≤ 128 - 2 ^ k := Nat.le_sub_of_add_le (Nat.add_le_add_left h2k 96)
      have hexp : wf i - wf i % 2 ^ (k + 1) < 128 - 2 ^ k :=
        lt_of_le_of_lt hle64 (lt_of_lt_of_le (by decide : 64 < 96) h96)
      exact Nat.pow_lt_pow_right Nat.one_lt_two hexp
    rw [stepShl128_word k (by omega) wf acc hwf128 hacc_lt]
    refine ih (by omega) _ fun i hi => ?_
    rw [hacc i hi]
    have hmod_step : wf i % 2 ^ (k + 1) = wf i % 2 ^ k + if (wf i).testBit k then 2 ^ k else 0 := by
      rw [Nat.mod_pow_succ, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (wf i / 2 ^ k) with h | h <;> simp [h]
    have hle_mod : wf i % 2 ^ (k + 1) ≤ wf i := Nat.mod_le _ _
    cases h : (wf i).testBit k
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hmod_step ⊢; rw [hmod_step, add_zero]
    · simp only [h, ↓reduceIte] at hmod_step ⊢
      rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)

theorem widthMask64_128_spec (wf : ℕ → ℕ) (hwf : ∀ i < R, wf i ≤ 64) :
    widthMask64_128 (word (2 ^ 128) R (fun _ => 1)) (word (2 ^ 128) R wf) =
      word (2 ^ 128) R (fun i => 2 ^ wf i - 1) := by
  unfold widthMask64_128 shlPow128
  have hwf128 : ∀ i < R, wf i < 2 ^ 128 := fun i hi => lt_2p128_of_le_64 (hwf i hi)
  have h1_lt64 : (1 : ℕ) < 2 ^ (128 - 2 ^ 6) := Nat.one_lt_two_pow (by omega)
  rw [stepShl128_word 6 le_rfl wf (fun _ => 1) hwf128 (fun _ _ => h1_lt64)]
  have h6 : shlPow128 (word (2 ^ 128) R (fun _ => 1)) 6 (word (2 ^ 128) R wf)
      (word (2 ^ 128) R fun i => if (wf i).testBit 6 then 1 * 2 ^ 2 ^ 6 else 1) =
      word (2 ^ 128) R (fun i => 2 ^ wf i) := by
    refine shlPow128_aux wf hwf 6 le_rfl _ fun i hi => ?_
    have hle := hwf i hi
    by_cases h64 : wf i = 64
    · rw [h64, show (64 : ℕ) = 2 ^ 6 by decide, Nat.testBit_two_pow_self, ite_eq_left rfl, one_mul, Nat.mod_self, Nat.sub_zero]
    · have hlt : wf i < 2 ^ 6 := by omega
      have hb : (wf i).testBit 6 = false := Nat.testBit_lt_two_pow hlt
      rw [hb, ite_eq_right Bool.false_ne_true, Nat.mod_eq_of_lt hlt, Nat.sub_self, pow_zero]
  rw [h6, word_sub (2 ^ 128) R _ _ (fun _ _ => Nat.one_le_two_pow)]

def minLane (W guard ones a b : ℕ) : ℕ :=
  let bit := ((guard + b - a) >>> (W - 1)) &&& ones
  let sel := (bit <<< W) - bit
  b ^^^ ((a ^^^ b) &&& sel)

theorem minLane_spec (W : ℕ) (hW : 2 ≤ W) (af bf : ℕ → ℕ)
    (ha : ∀ i < R, af i < 2 ^ (W - 1)) (hb : ∀ i < R, bf i < 2 ^ (W - 1)) :
    minLane W (word (2 ^ W) R (fun _ => 2 ^ (W - 1))) (word (2 ^ W) R (fun _ => 1))
      (word (2 ^ W) R af) (word (2 ^ W) R bf) =
      word (2 ^ W) R (fun i => min (af i) (bf i)) := by
  unfold minLane; dsimp only
  have hWpos : 0 < W := by omega
  have hdiff_lt : ∀ i < R, 2 ^ (W - 1) + bf i - af i < 2 ^ W := fun i hi => by
    have := hb i hi
    have hpow : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
      calc 2 ^ W = 2 ^ ((W - 1) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 1) * 2 := pow_succ _ _
        _ = 2 ^ (W - 1) + 2 ^ (W - 1) := by ring
    omega
  rw [word_add, word_sub (2 ^ W) R _ _ (fun i hi => le_of_lt (lt_of_lt_of_le (ha i hi) (Nat.le_add_right _ _))),
    show word (2 ^ W) R (fun _ => 1) = word (2 ^ W) R (fun _ => 2 ^ 1 - 1) from word_congr fun _ _ => rfl,
    word_shr_mask hWpos (by omega) _ hdiff_lt]
  have hbit_eq : ∀ i < R, ((2 ^ (W - 1) + bf i - af i) >>> (W - 1)) % 2 ^ 1 =
      if af i ≤ bf i then 1 else 0 := fun i hi => by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    have h1 := ha i hi; have h2 := hb i hi
    by_cases hle : af i ≤ bf i
    · rw [ite_eq_left hle]
      have hq : (2 ^ (W - 1) + bf i - af i) / 2 ^ (W - 1) = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hq]
    · rw [ite_eq_right hle]
      have hq : (2 ^ (W - 1) + bf i - af i) / 2 ^ (W - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq]
  rw [word_congr hbit_eq, word_shl_const,
    word_sub (2 ^ W) R _ _ (fun i _ => by
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
      · simp)]
  have hsel_eq : ∀ i < R, (if af i ≤ bf i then 1 else 0) <<< W - (if af i ≤ bf i then 1 else 0) =
      if af i ≤ bf i then 2 ^ W - 1 else 0 := fun i _ => by
    split_ifs
    · rw [Nat.shiftLeft_eq, one_mul]
    · simp
  have haW : ∀ i < R, af i < 2 ^ W := fun i hi =>
    lt_of_lt_of_le (ha i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  have hbW : ∀ i < R, bf i < 2 ^ W := fun i hi =>
    lt_of_lt_of_le (hb i hi) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  rw [word_congr hsel_eq, word_xor hWpos af bf haW hbW,
    word_and hWpos _ _ (fun i hi => Nat.xor_lt_two_pow (haW i hi) (hbW i hi))
      (fun i _ => by split_ifs; exact Nat.sub_lt (Nat.two_pow_pos W) Nat.zero_lt_one; exact Nat.two_pow_pos W),
    word_xor hWpos bf _ hbW (fun i hi => Nat.and_lt_two_pow _ (by
      split_ifs; exact Nat.sub_lt (Nat.two_pow_pos W) Nat.zero_lt_one; exact Nat.two_pow_pos W))]
  refine word_congr fun i hi => ?_
  by_cases hle : af i ≤ bf i
  · rw [ite_eq_left hle, min_eq_left hle, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (haW i hi) (hbW i hi)),
      Nat.xor_comm (af i) (bf i), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [ite_eq_right hle, min_eq_right (by omega), Nat.and_zero, Nat.xor_zero]

def allLeLane (guard ones c w : ℕ) : Bool :=
  ((guard + ones * c - w) &&& guard) == guard

theorem allLeLane_spec (W c : ℕ) (hW : 2 ≤ W) (hc : c < 2 ^ (W - 1))
    (wf : ℕ → ℕ) (hw : ∀ i < R, wf i < 2 ^ (W - 1))
    (hok : allLeLane (word (2 ^ W) R (fun _ => 2 ^ (W - 1))) (word (2 ^ W) R (fun _ => 1))
      c (word (2 ^ W) R wf) = true) :
    ∀ i < R, wf i ≤ c := by
  unfold allLeLane at hok
  rw [beq_iff_eq, word_const_mul, word_add,
    word_sub (2 ^ W) R _ _ (fun i hi => le_of_lt (lt_of_lt_of_le (hw i hi) (Nat.le_add_right _ _)))] at hok
  have hWpos : 0 < W := by omega
  have hdiff_lt : ∀ i < R, 2 ^ (W - 1) + c - wf i < 2 ^ W := fun i hi => by
    have hpow : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
      calc 2 ^ W = 2 ^ ((W - 1) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 1) * 2 := pow_succ _ _
        _ = 2 ^ (W - 1) + 2 ^ (W - 1) := by ring
    omega
  have hg_lt : ∀ i < R, 2 ^ (W - 1) < 2 ^ W := fun _ _ =>
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  rw [word_and hWpos _ _ hdiff_lt hg_lt] at hok
  intro i hi
  have hlane := congrArg (lane W i) hok
  rw [lane_word W R _ (fun j hj => Nat.and_lt_two_pow _ (hg_lt j hj)) hi,
    lane_word W R _ hg_lt hi] at hlane
  have hbit := congrArg (fun x => x.testBit (W - 1)) hlane
  simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  by_contra hgt
  have hlt_pow : 2 ^ (W - 1) + c - wf i < 2 ^ (W - 1) := by omega
  rw [Nat.testBit_lt_two_pow hlt_pow] at hbit
  exact Bool.false_ne_true hbit

end BaseSieve128

open Finset T784G4.Spec T784G4.Stage1.SwarSound T784G4.Stage1.BaseSieve128
open T784G4.Const (M R B r0 off nRows lenB L1 W1 qSplit wheel nAnchors Q Q56 eps1)

structure BaseData where
  h1_0 : ℕ
  h1_1 : ℕ
  h1_2 : ℕ
  P1 : ℕ
  Q1 : ℕ
  wcB : ℕ

def BaseData.Valid (sm : SplitMap) (d : BaseData) : Prop :=
  d.h1_0 = T784G4.Const.word (2 ^ W1) L1 (fun i => sm.h1 i) ∧
  d.h1_1 = T784G4.Const.word (2 ^ W1) L1 (fun i => sm.h1 (L1 + i)) ∧
  d.h1_2 = T784G4.Const.word (2 ^ W1) L1 (fun i => sm.h1 (2 * L1 + i)) ∧
  d.P1 = ∑ i ∈ range lenB, sm.h1 i ∧
  d.Q1 = ∑ i ∈ range lenB, i * sm.h1 i ∧
  d.wcB = wheelCount wheel (B : ℝ)

structure Ctx128 where
  rowPoly128 : ℕ
  ones128 : ℕ
  guard128 : ℕ
  mask32 : ℕ
  mask48 : ℕ
  mask50 : ℕ
  mask80 : ℕ
  mask26 : ℕ
  add63 : ℕ
  valB : ℕ
  val64 : ℕ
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
  swar128 : Swar128Ctx
  ones48 : ℕ
  guard48 : ℕ
  m6_48 : ℕ
  m12_48 : ℕ
  m13_48 : ℕ
  m26_48 : ℕ
  m32_48 : ℕ
  m25_48 : ℕ
  half20_48 : ℕ
  D48 : ℕ
  cm48_128 : List ℕ
  cm12_48 : List ℕ
  b48 : ℕ
  b48sq : ℕ

def mkCtx128 : Ctx128 :=
  let ones128 := repPow 128 1 15
  let ones48 := repPow 48 1 15
  let mask50 := ones128 * (((1 : ℕ) <<< 50) - 1)
  let b48 := ((1 : ℕ) <<< 48) - 1
  let b48a := b48
  { rowPoly128 := mkRowPoly128 ones128 mask50,
    ones128 := ones128,
    guard128 := ones128 * ((1 : ℕ) <<< 127),
    mask32 := ones128 * (((1 : ℕ) <<< 32) - 1),
    mask48 := ones128 * (((1 : ℕ) <<< 48) - 1),
    mask50 := mask50,
    mask80 := ones128 * (((1 : ℕ) <<< 80) - 1),
    mask26 := ones128 * (((1 : ℕ) <<< 26) - 1),
    add63 := ones128 * 63,
    valB := ones128 * ((1 : ℕ) <<< 30),
    val64 := ones128 * 64,
    p3 := ones128 * patMulOdd64 3,
    p5 := ones128 * patMulOdd64 5,
    p7 := ones128 * patMulOdd64 7,
    p11 := ones128 * patMulOdd64 11,
    p13 := ones128 * patMulOdd64 13,
    p17 := ones128 * patMulOdd64 17,
    p19 := ones128 * patMulOdd64 19,
    p23 := ones128 * patMulOdd64 23,
    p29 := ones128 * patMulOdd64 29,
    p31 := ones128 * patMulOdd64 31,
    p37 := ones128 * patMulOdd64 37,
    swar128 := mkSwar128Ctx 15,
    ones48 := ones48,
    guard48 := ones48 * ((1 : ℕ) <<< 47),
    m6_48 := ones48 * (((1 : ℕ) <<< 6) - 1),
    m12_48 := ones48 * (((1 : ℕ) <<< 12) - 1),
    m13_48 := ones48 * (((1 : ℕ) <<< 13) - 1),
    m26_48 := ones48 * (((1 : ℕ) <<< 26) - 1),
    m32_48 := ones48 * (((1 : ℕ) <<< 32) - 1),
    m25_48 := ones48 * (((1 : ℕ) <<< 25) - 1),
    half20_48 := ones48 * ((1 : ℕ) <<< 20),
    D48 := mkD48 ones48,
    cm48_128 := compactMasksFast 48 128 15 15,
    cm12_48 := compactMasksFast 12 48 15 15,
    b48 := b48,
    b48sq := b48 * b48a }

def Ctx128.Valid (ctx : Ctx128) : Prop :=
  ctx.rowPoly128 = word (2 ^ 128) R (fun i => MicroAnchor.poly5_50 i) ∧
  ctx.ones128 = word (2 ^ 128) R (fun _ => 1) ∧
  ctx.guard128 = word (2 ^ 128) R (fun _ => 2 ^ 127) ∧
  ctx.mask32 = word (2 ^ 128) R (fun _ => 2 ^ 32 - 1) ∧
  ctx.mask48 = word (2 ^ 128) R (fun _ => 2 ^ 48 - 1) ∧
  ctx.mask50 = word (2 ^ 128) R (fun _ => 2 ^ 50 - 1) ∧
  ctx.mask80 = word (2 ^ 128) R (fun _ => 2 ^ 80 - 1) ∧
  ctx.mask26 = word (2 ^ 128) R (fun _ => 2 ^ 26 - 1) ∧
  ctx.add63 = word (2 ^ 128) R (fun _ => 63) ∧
  ctx.valB = word (2 ^ 128) R (fun _ => B) ∧
  ctx.val64 = word (2 ^ 128) R (fun _ => 64) ∧
  ctx.p3 = word (2 ^ 128) R (fun _ => patMulOdd64 3) ∧
  ctx.p5 = word (2 ^ 128) R (fun _ => patMulOdd64 5) ∧
  ctx.p7 = word (2 ^ 128) R (fun _ => patMulOdd64 7) ∧
  ctx.p11 = word (2 ^ 128) R (fun _ => patMulOdd64 11) ∧
  ctx.p13 = word (2 ^ 128) R (fun _ => patMulOdd64 13) ∧
  ctx.p17 = word (2 ^ 128) R (fun _ => patMulOdd64 17) ∧
  ctx.p19 = word (2 ^ 128) R (fun _ => patMulOdd64 19) ∧
  ctx.p23 = word (2 ^ 128) R (fun _ => patMulOdd64 23) ∧
  ctx.p29 = word (2 ^ 128) R (fun _ => patMulOdd64 29) ∧
  ctx.p31 = word (2 ^ 128) R (fun _ => patMulOdd64 31) ∧
  ctx.p37 = word (2 ^ 128) R (fun _ => patMulOdd64 37) ∧
  ctx.swar128 = mkSwar128Ctx 15 ∧
  ctx.ones48 = word (2 ^ 48) R (fun _ => 1) ∧
  ctx.guard48 = word (2 ^ 48) R (fun _ => 2 ^ 47) ∧
  ctx.m6_48 = word (2 ^ 48) R (fun _ => 2 ^ 6 - 1) ∧
  ctx.m12_48 = word (2 ^ 48) R (fun _ => 2 ^ 12 - 1) ∧
  ctx.m13_48 = word (2 ^ 48) R (fun _ => 2 ^ 13 - 1) ∧
  ctx.m26_48 = word (2 ^ 48) R (fun _ => 2 ^ 26 - 1) ∧
  ctx.m32_48 = word (2 ^ 48) R (fun _ => 2 ^ 32 - 1) ∧
  ctx.m25_48 = word (2 ^ 48) R (fun _ => 2 ^ 25 - 1) ∧
  ctx.half20_48 = word (2 ^ 48) R (fun _ => 2 ^ 20) ∧
  ctx.D48 = word (2 ^ 48) R (fun i => MicroAnchor.polyD23 i) ∧
  ctx.cm48_128 = compactMasksFast 48 128 15 15 ∧
  ctx.cm12_48 = compactMasksFast 12 48 15 15 ∧
  ctx.b48 = 2 ^ 48 - 1 ∧
  ctx.b48sq = (2 ^ 48 - 1) * (2 ^ 48 - 1)

theorem mkCtx128_valid : mkCtx128.Valid := by
  have h128 : repPow 128 1 15 = word (2 ^ 128) R (fun _ => 1) := repPow_eq_word 128 1 15 (by decide)
  have h48 : repPow 48 1 15 = word (2 ^ 48) R (fun _ => 1) := repPow_eq_word 48 1 15 (by decide)
  have hb48 : ((1 : ℕ) <<< 48) - 1 = 2 ^ 48 - 1 := by simp only [Nat.shiftLeft_eq, one_mul]
  refine ⟨mkRowPoly128_spec, h128, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
    h48, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mkD48_spec, rfl, rfl, hb48, by dsimp only [mkCtx128]; rw [hb48]⟩ <;>
    (dsimp only [mkCtx128]; (try rw [h128]); (try rw [h48]); rw [word_const_mul]; first | done | exact word_congr fun _ _ => by simp only [Nat.shiftLeft_eq, one_mul, B])

def live1Odd128 (ctx : Ctx128) (mLo wOdd : ℕ) : ℕ :=
  let c := copOdd128 ctx.ones128 ctx.mask32 ctx.add63 mLo
  wOdd
    &&& c 3 11453246123 2
    &&& c 5 6871947674 3
    &&& c 7 4908534053 4
    &&& c 11 3123612579 6
    &&& c 13 2643056798 7
    &&& c 17 2021161081 9
    &&& c 19 1808407283 10
    &&& c 23 1493901669 12
    &&& c 29 1184818565 15
    &&& c 31 1108378658 16
    &&& c 37 928641578 19

theorem word_and_ite1 (f : ℕ → ℕ) (hf : ∀ i < R, f i ≤ 1) (P : ℕ → Prop) [DecidablePred P] :
    word (2 ^ 128) R f &&& word (2 ^ 128) R (fun i => if P i then 1 else 0) =
      word (2 ^ 128) R (fun i => if f i = 1 ∧ P i then 1 else 0) := by
  have hf' : ∀ i < R, f i < 2 ^ 128 := fun i hi => lt_of_le_of_lt (hf i hi) (by norm_num)
  have hp' : ∀ i < R, (if P i then 1 else 0) < 2 ^ 128 := fun _ _ => by split_ifs <;> norm_num
  rw [word_and (by decide : 0 < 128) f _ hf' hp']
  refine word_congr fun i hi => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hf i hi) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; by_cases hP : P i <;> simp [hP]

theorem word_and_ite_pair (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    word (2 ^ 128) R (fun i => if P i then 1 else 0) &&&
      word (2 ^ 128) R (fun i => if Q i then 1 else 0) =
    word (2 ^ 128) R (fun i => if P i ∧ Q i then 1 else 0) := by
  have hp' : ∀ i < R, (if P i then 1 else 0) < 2 ^ 128 := fun _ _ => by split_ifs <;> norm_num
  have hq' : ∀ i < R, (if Q i then 1 else 0) < 2 ^ 128 := fun _ _ => by split_ifs <;> norm_num
  rw [word_and (by decide : 0 < 128) _ _ hp' hq']
  refine word_congr fun i _ => ?_
  by_cases hP : P i <;> by_cases hQ : Q i <;> simp [hP, hQ]

theorem live1Odd128_spec (ctx : Ctx128) (hctx : ctx.Valid) (mLoF wOddF : ℕ → ℕ)
    (hmLo : ∀ i < R, mLoF i ≤ 2 ^ 29) (hw : ∀ i < R, wOddF i ≤ 1) :
    live1Odd128 ctx (word (2 ^ 128) R mLoF) (word (2 ^ 128) R wOddF) =
      word (2 ^ 128) R (fun i => if wOddF i = 1 ∧ (2 * mLoF i + 1).Coprime wheel then 1 else 0) := by
  rcases hctx with ⟨_, hones, _, hm32, _, _, _, _, h63, _⟩
  unfold live1Odd128; dsimp only; rw [hones, hm32, h63]
  have hc3 := copOdd128_spec (p := 3) (m := 11453246123) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc5 := copOdd128_spec (p := 5) (m := 6871947674) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc7 := copOdd128_spec (p := 7) (m := 4908534053) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc11 := copOdd128_spec (p := 11) (m := 3123612579) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc13 := copOdd128_spec (p := 13) (m := 2643056798) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc17 := copOdd128_spec (p := 17) (m := 2021161081) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc19 := copOdd128_spec (p := 19) (m := 1808407283) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc23 := copOdd128_spec (p := 23) (m := 1493901669) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc29 := copOdd128_spec (p := 29) (m := 1184818565) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc31 := copOdd128_spec (p := 31) (m := 1108378658) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hc37 := copOdd128_spec (p := 37) (m := 928641578) (vmax := 2 ^ 29) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  rw [hc3, hc5, hc7, hc11, hc13, hc17, hc19, hc23, hc29, hc31, hc37]
  rw [word_and_ite1 _ hw,
    word_and_ite_pair, word_and_ite_pair, word_and_ite_pair, word_and_ite_pair, word_and_ite_pair,
    word_and_ite_pair, word_and_ite_pair, word_and_ite_pair, word_and_ite_pair, word_and_ite_pair]
  refine word_congr fun i _ => ?_
  have hcop_iff : (2 * mLoF i + 1).Coprime wheel ↔
      (2 * mLoF i + 1).Coprime 3 ∧ (2 * mLoF i + 1).Coprime 5 ∧ (2 * mLoF i + 1).Coprime 7 ∧
      (2 * mLoF i + 1).Coprime 11 ∧ (2 * mLoF i + 1).Coprime 13 ∧ (2 * mLoF i + 1).Coprime 17 ∧
      (2 * mLoF i + 1).Coprime 19 ∧ (2 * mLoF i + 1).Coprime 23 ∧ (2 * mLoF i + 1).Coprime 29 ∧
      (2 * mLoF i + 1).Coprime 31 ∧ (2 * mLoF i + 1).Coprime 37 := by
    change (2 * mLoF i + 1).Coprime wheel37 ↔ _
    rw [odd_coprime_wheel_iff,
      odd_coprime_iff _ 3 (by decide) (by decide), odd_coprime_iff _ 5 (by decide) (by decide),
      odd_coprime_iff _ 7 (by decide) (by decide), odd_coprime_iff _ 11 (by decide) (by decide),
      odd_coprime_iff _ 13 (by decide) (by decide), odd_coprime_iff _ 17 (by decide) (by decide),
      odd_coprime_iff _ 19 (by decide) (by decide), odd_coprime_iff _ 23 (by decide) (by decide),
      odd_coprime_iff _ 29 (by decide) (by decide), odd_coprime_iff _ 31 (by decide) (by decide),
      odd_coprime_iff _ 37 (by decide) (by decide)]
  refine if_congr ?_ rfl rfl
  simp only [hcop_iff, and_assoc]

def live64Odd128 (ctx : Ctx128) (mLo wOdd : ℕ) : ℕ × ℕ :=
  let r := rem128 ctx.mask32 mLo
  let sh := shiftByRem128 ctx.ones128
  let bad :=
    sh 2 (r 3 11453246123) ctx.p3 |||
    sh 3 (r 5 6871947674) ctx.p5 |||
    sh 3 (r 7 4908534053) ctx.p7 |||
    sh 4 (r 11 3123612579) ctx.p11 |||
    sh 4 (r 13 2643056798) ctx.p13 |||
    sh 5 (r 17 2021161081) ctx.p17 |||
    sh 5 (r 19 1808407283) ctx.p19 |||
    sh 5 (r 23 1493901669) ctx.p23 |||
    sh 5 (r 29 1184818565) ctx.p29 |||
    sh 5 (r 31 1108378658) ctx.p31 |||
    sh 6 (r 37 928641578) ctx.p37
  let wm := widthMask64_128 ctx.ones128 wOdd
  let live := wm ^^^ (bad &&& wm)
  swar128CntMomRowCtx ctx.swar128 live

theorem sum_range_two_pow (n : ℕ) : ∑ k ∈ range n, 2 ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ t iht =>
    rw [Finset.sum_range_succ, iht, Nat.pow_succ]
    have := Nat.one_le_two_pow (n := t)
    set p := 2 ^ t
    omega

theorem sum_pow2_ite_testBit (n b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k ∈ range n, if P k then 2 ^ k else 0).testBit b = (decide (b < n) && decide (P b)) := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ]
    have hltm : ∑ k ∈ range m, (if P k then 2 ^ k else 0) < 2 ^ m := by
      have hle : ∑ k ∈ range m, (if P k then 2 ^ k else 0) ≤ ∑ k ∈ range m, 2 ^ k :=
        Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
      rw [sum_range_two_pow] at hle
      have := Nat.one_le_two_pow (n := m); omega
    by_cases hPm : P m
    · rw [ite_eq_left hPm]
      have hor : (∑ k ∈ range m, if P k then 2 ^ k else 0) + 2 ^ m =
          (∑ k ∈ range m, if P k then 2 ^ k else 0) ||| ((1 : ℕ) <<< m) := by
        rw [or_shiftLeft_eq_add hltm, mul_one]
      rw [hor, Nat.testBit_or, ihm, Nat.testBit_shiftLeft]
      by_cases hbm : b = m
      · subst hbm; simp [hPm]
      · by_cases hlt : b < m
        · simp [hlt, show b < m + 1 by omega, show ¬ m ≤ b by omega]
        · have hne : 0 < b - m := by omega
          have htb1 : (1 : ℕ).testBit (b - m) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hlt1 : 1 < 2 ^ (b - m) := by
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (b - m) := Nat.pow_le_pow_right (by decide : 0 < 2) hne
            rw [Nat.div_eq_of_lt hlt1]; rfl
          simp [hlt, show ¬ b < m + 1 by omega, htb1]
    · rw [ite_eq_right hPm, add_zero, ihm]
      by_cases hbm : b = m
      · subst hbm; simp [hPm]
      · by_cases hlt : b < m <;> simp [hlt, show b < m + 1 ↔ b < m by omega]

theorem live64Odd128_live_eq (ctx : Ctx128) (hctx : ctx.Valid) (mLoF wOddF : ℕ → ℕ)
    (hmLo : ∀ i < R, mLoF i ≤ 2 ^ 29 + 64) (hw : ∀ i < R, wOddF i ≤ 64) :
    let r := rem128 ctx.mask32 (word (2 ^ 128) R mLoF)
    let sh := shiftByRem128 ctx.ones128
    let bad :=
      sh 2 (r 3 11453246123) ctx.p3 |||
    sh 3 (r 5 6871947674) ctx.p5 |||
    sh 3 (r 7 4908534053) ctx.p7 |||
    sh 4 (r 11 3123612579) ctx.p11 |||
    sh 4 (r 13 2643056798) ctx.p13 |||
    sh 5 (r 17 2021161081) ctx.p17 |||
    sh 5 (r 19 1808407283) ctx.p19 |||
    sh 5 (r 23 1493901669) ctx.p23 |||
    sh 5 (r 29 1184818565) ctx.p29 |||
    sh 5 (r 31 1108378658) ctx.p31 |||
    sh 6 (r 37 928641578) ctx.p37
    let wm := widthMask64_128 ctx.ones128 (word (2 ^ 128) R wOddF)
    wm ^^^ (bad &&& wm) = word (2 ^ 128) R (fun i =>
      ∑ b ∈ range (wOddF i), if (2 * (mLoF i + b) + 1).Coprime wheel then 2 ^ b else 0) := by
  intro r sh bad wm
  rcases hctx with ⟨_, hones, _, hm32, _, _, _, _, _, _, _,
    hp3, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, hp31, hp37, _⟩
  have hr3 := rem128_spec (p := 3) (m := 11453246123) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr5 := rem128_spec (p := 5) (m := 6871947674) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr7 := rem128_spec (p := 7) (m := 4908534053) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr11 := rem128_spec (p := 11) (m := 3123612579) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr13 := rem128_spec (p := 13) (m := 2643056798) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr17 := rem128_spec (p := 17) (m := 2021161081) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr19 := rem128_spec (p := 19) (m := 1808407283) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr23 := rem128_spec (p := 23) (m := 1493901669) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr29 := rem128_spec (p := 29) (m := 1184818565) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr31 := rem128_spec (p := 31) (m := 1108378658) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hr37 := rem128_spec (p := 37) (m := 928641578) (vmax := 2 ^ 29 + 64) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mLoF hmLo
  have hs3 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 2 (word (2 ^ 128) R (fun j => mLoF j % 3)) (word (2 ^ 128) R (fun _ => patMulOdd64 3))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 3 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 3) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 2 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 3 = 128 * i + (b + mLoF i % 3) by omega,
      word_testBit (fun _ => patMulOdd64 3) (fun _ _ => patMulOdd64_lt 3 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 3); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 3 < 64 + 3 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 3); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 3) + 1) % 3 = (2 * (mLoF i + b) + 1) % 3 := by
      have hdm := Nat.div_add_mod (mLoF i) 3
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 3) + 1 + 3 * (2 * (mLoF i / 3)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs5 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 3 (word (2 ^ 128) R (fun j => mLoF j % 5)) (word (2 ^ 128) R (fun _ => patMulOdd64 5))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 5 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 5) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 3 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 5 = 128 * i + (b + mLoF i % 5) by omega,
      word_testBit (fun _ => patMulOdd64 5) (fun _ _ => patMulOdd64_lt 5 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 5); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 5 < 64 + 5 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 5); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 5) + 1) % 5 = (2 * (mLoF i + b) + 1) % 5 := by
      have hdm := Nat.div_add_mod (mLoF i) 5
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 5) + 1 + 5 * (2 * (mLoF i / 5)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs7 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 3 (word (2 ^ 128) R (fun j => mLoF j % 7)) (word (2 ^ 128) R (fun _ => patMulOdd64 7))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 7 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 7) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 3 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 7 = 128 * i + (b + mLoF i % 7) by omega,
      word_testBit (fun _ => patMulOdd64 7) (fun _ _ => patMulOdd64_lt 7 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 7); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 7 < 64 + 7 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 7); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 7) + 1) % 7 = (2 * (mLoF i + b) + 1) % 7 := by
      have hdm := Nat.div_add_mod (mLoF i) 7
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 7) + 1 + 7 * (2 * (mLoF i / 7)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs11 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 4 (word (2 ^ 128) R (fun j => mLoF j % 11)) (word (2 ^ 128) R (fun _ => patMulOdd64 11))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 11 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 11) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 4 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 11 = 128 * i + (b + mLoF i % 11) by omega,
      word_testBit (fun _ => patMulOdd64 11) (fun _ _ => patMulOdd64_lt 11 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 11); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 11 < 64 + 11 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 11); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 11) + 1) % 11 = (2 * (mLoF i + b) + 1) % 11 := by
      have hdm := Nat.div_add_mod (mLoF i) 11
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 11) + 1 + 11 * (2 * (mLoF i / 11)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs13 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 4 (word (2 ^ 128) R (fun j => mLoF j % 13)) (word (2 ^ 128) R (fun _ => patMulOdd64 13))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 13 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 13) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 4 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 13 = 128 * i + (b + mLoF i % 13) by omega,
      word_testBit (fun _ => patMulOdd64 13) (fun _ _ => patMulOdd64_lt 13 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 13); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 13 < 64 + 13 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 13); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 13) + 1) % 13 = (2 * (mLoF i + b) + 1) % 13 := by
      have hdm := Nat.div_add_mod (mLoF i) 13
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 13) + 1 + 13 * (2 * (mLoF i / 13)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs17 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 5 (word (2 ^ 128) R (fun j => mLoF j % 17)) (word (2 ^ 128) R (fun _ => patMulOdd64 17))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 17 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 17) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 5 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 17 = 128 * i + (b + mLoF i % 17) by omega,
      word_testBit (fun _ => patMulOdd64 17) (fun _ _ => patMulOdd64_lt 17 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 17); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 17 < 64 + 17 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 17); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 17) + 1) % 17 = (2 * (mLoF i + b) + 1) % 17 := by
      have hdm := Nat.div_add_mod (mLoF i) 17
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 17) + 1 + 17 * (2 * (mLoF i / 17)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs19 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 5 (word (2 ^ 128) R (fun j => mLoF j % 19)) (word (2 ^ 128) R (fun _ => patMulOdd64 19))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 19 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 19) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 5 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 19 = 128 * i + (b + mLoF i % 19) by omega,
      word_testBit (fun _ => patMulOdd64 19) (fun _ _ => patMulOdd64_lt 19 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 19); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 19 < 64 + 19 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 19); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 19) + 1) % 19 = (2 * (mLoF i + b) + 1) % 19 := by
      have hdm := Nat.div_add_mod (mLoF i) 19
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 19) + 1 + 19 * (2 * (mLoF i / 19)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs23 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 5 (word (2 ^ 128) R (fun j => mLoF j % 23)) (word (2 ^ 128) R (fun _ => patMulOdd64 23))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 23 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 23) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 5 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 23 = 128 * i + (b + mLoF i % 23) by omega,
      word_testBit (fun _ => patMulOdd64 23) (fun _ _ => patMulOdd64_lt 23 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 23); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 23 < 64 + 23 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 23); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 23) + 1) % 23 = (2 * (mLoF i + b) + 1) % 23 := by
      have hdm := Nat.div_add_mod (mLoF i) 23
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 23) + 1 + 23 * (2 * (mLoF i / 23)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs29 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 5 (word (2 ^ 128) R (fun j => mLoF j % 29)) (word (2 ^ 128) R (fun _ => patMulOdd64 29))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 29 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 29) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 5 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 29 = 128 * i + (b + mLoF i % 29) by omega,
      word_testBit (fun _ => patMulOdd64 29) (fun _ _ => patMulOdd64_lt 29 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 29); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 29 < 64 + 29 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 29); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 29) + 1) % 29 = (2 * (mLoF i + b) + 1) % 29 := by
      have hdm := Nat.div_add_mod (mLoF i) 29
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 29) + 1 + 29 * (2 * (mLoF i / 29)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs31 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 5 (word (2 ^ 128) R (fun j => mLoF j % 31)) (word (2 ^ 128) R (fun _ => patMulOdd64 31))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 31 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 31) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 5 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 31 = 128 * i + (b + mLoF i % 31) by omega,
      word_testBit (fun _ => patMulOdd64 31) (fun _ _ => patMulOdd64_lt 31 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 31); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 31 < 64 + 31 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 31); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 31) + 1) % 31 = (2 * (mLoF i + b) + 1) % 31 := by
      have hdm := Nat.div_add_mod (mLoF i) 31
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 31) + 1 + 31 * (2 * (mLoF i / 31)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hs37 : ∀ i < R, ∀ b < 64, (shiftByRem128 (word (2 ^ 128) R (fun _ => 1)) 6 (word (2 ^ 128) R (fun j => mLoF j % 37)) (word (2 ^ 128) R (fun _ => patMulOdd64 37))).testBit (128 * i + b) = decide ((2 * (mLoF i + b) + 1) % 37 = 0) := fun i hi b hb => by
    rw [shiftByRem128_testBit (fun j => mLoF j % 37) (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) 6 (by decide) _ i b hi (by omega),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      show 128 * i + b + mLoF i % 37 = 128 * i + (b + mLoF i % 37) by omega,
      word_testBit (fun _ => patMulOdd64 37) (fun _ _ => patMulOdd64_lt 37 (by decide)) hi (by have := Nat.mod_lt (mLoF i) (by decide : 0 < 37); omega),
      patMulOdd64_testBit]
    have hltp : b + mLoF i % 37 < 64 + 37 := by have := Nat.mod_lt (mLoF i) (by decide : 0 < 37); omega
    simp only [hltp, decide_true, Bool.true_and]
    have hmodp : (2 * (b + mLoF i % 37) + 1) % 37 = (2 * (mLoF i + b) + 1) % 37 := by
      have hdm := Nat.div_add_mod (mLoF i) 37
      have heq : 2 * (mLoF i + b) + 1 = 2 * (b + mLoF i % 37) + 1 + 37 * (2 * (mLoF i / 37)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hmodp]
  have hwm : wm = word (2 ^ 128) R (fun i => 2 ^ wOddF i - 1) := by
    dsimp [wm]; rw [hones]; exact widthMask64_128_spec wOddF hw
  let lf (i : ℕ) : ℕ := ∑ b ∈ range (wOddF i), if (2 * (mLoF i + b) + 1).Coprime wheel then 2 ^ b else 0
  have hlf_lt : ∀ i < R, lf i < 2 ^ 128 := fun i hi => by
    have h1 : lf i < 2 ^ wOddF i := by
      dsimp [lf]
      have hle : ∑ b ∈ range (wOddF i), (if (2 * (mLoF i + b) + 1).Coprime wheel then 2 ^ b else 0) ≤
          ∑ b ∈ range (wOddF i), 2 ^ b := Finset.sum_le_sum fun b _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
      rw [sum_range_two_pow] at hle
      have := Nat.one_le_two_pow (n := wOddF i); omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hw i hi; omega))
  have hlf_tb : ∀ i < R, ∀ b < 128, (lf i).testBit b = (decide (b < wOddF i) && decide ((2 * (mLoF i + b) + 1).Coprime wheel)) :=
    fun i _ b _ => sum_pow2_ite_testBit (wOddF i) b (fun k => (2 * (mLoF i + k) + 1).Coprime wheel)
  change wm ^^^ (bad &&& wm) = word (2 ^ 128) R lf
  refine word_eq_of_testBit (w := 128) (by decide) lf hlf_lt ?_ ?_
  · intro i hi b hb
    rw [Nat.testBit_xor, Nat.testBit_and, hwm,
      word_testBit (fun j => 2 ^ wOddF j - 1) (fun j hj => lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hw j hj; omega))) hi hb,
      Nat.testBit_two_pow_sub_one, hlf_tb i hi b hb]
    by_cases hbw : b < wOddF i
    · simp only [hbw, decide_true, Bool.and_true, Bool.true_and, Bool.true_xor]
      have hb64 : b < 64 := lt_of_lt_of_le hbw (hw i hi)
      dsimp only [bad, sh, r]
      rw [hones, hm32, hp3, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, hp31, hp37,
        hr3, hr5, hr7, hr11, hr13, hr17, hr19, hr23, hr29, hr31, hr37]
      simp only [Nat.testBit_or]
      rw [hs3 i hi b hb64, hs5 i hi b hb64, hs7 i hi b hb64, hs11 i hi b hb64, hs13 i hi b hb64,
        hs17 i hi b hb64, hs19 i hi b hb64, hs23 i hi b hb64, hs29 i hi b hb64, hs31 i hi b hb64, hs37 i hi b hb64]
      have hdiv_iff : ∀ p : ℕ, Nat.Prime p → p ≠ 2 →
          ((2 * (mLoF i + b) + 1) % p = 0 ↔ ¬ (2 * (mLoF i + b) + 1).Coprime p) := fun p hp _ => by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not, Nat.dvd_iff_mod_eq_zero]
      have hcop_iff : (2 * (mLoF i + b) + 1).Coprime wheel ↔
          (2 * (mLoF i + b) + 1).Coprime 3 ∧ (2 * (mLoF i + b) + 1).Coprime 5 ∧
          (2 * (mLoF i + b) + 1).Coprime 7 ∧ (2 * (mLoF i + b) + 1).Coprime 11 ∧
          (2 * (mLoF i + b) + 1).Coprime 13 ∧ (2 * (mLoF i + b) + 1).Coprime 17 ∧
          (2 * (mLoF i + b) + 1).Coprime 19 ∧ (2 * (mLoF i + b) + 1).Coprime 23 ∧
          (2 * (mLoF i + b) + 1).Coprime 29 ∧ (2 * (mLoF i + b) + 1).Coprime 31 ∧
          (2 * (mLoF i + b) + 1).Coprime 37 := by
        change (2 * (mLoF i + b) + 1).Coprime wheel37 ↔ _
        rw [odd_coprime_wheel_iff,
          odd_coprime_iff _ 3 (by decide) (by decide), odd_coprime_iff _ 5 (by decide) (by decide),
          odd_coprime_iff _ 7 (by decide) (by decide), odd_coprime_iff _ 11 (by decide) (by decide),
          odd_coprime_iff _ 13 (by decide) (by decide), odd_coprime_iff _ 17 (by decide) (by decide),
          odd_coprime_iff _ 19 (by decide) (by decide), odd_coprime_iff _ 23 (by decide) (by decide),
          odd_coprime_iff _ 29 (by decide) (by decide), odd_coprime_iff _ 31 (by decide) (by decide),
          odd_coprime_iff _ 37 (by decide) (by decide)]
      have hbn : ∀ x y : Bool, ((!x) = y) ↔ (¬(x = true) ↔ y = true) := by decide
      rw [hbn, decide_eq_true_eq, hcop_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq,
        hdiv_iff 3 (by decide) (by decide), hdiv_iff 5 (by decide) (by decide),
        hdiv_iff 7 (by decide) (by decide), hdiv_iff 11 (by decide) (by decide),
        hdiv_iff 13 (by decide) (by decide), hdiv_iff 17 (by decide) (by decide),
        hdiv_iff 19 (by decide) (by decide), hdiv_iff 23 (by decide) (by decide),
        hdiv_iff 29 (by decide) (by decide), hdiv_iff 31 (by decide) (by decide),
        hdiv_iff 37 (by decide) (by decide), not_or, not_not, and_assoc]
    · simp [hbw]
  · intro t ht
    rw [Nat.testBit_xor, Nat.testBit_and, hwm,
      high_bit (fun j => 2 ^ wOddF j - 1) (fun j hj => lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hw j hj; omega))) ht]
    simp

end T784G4.Stage1

end
