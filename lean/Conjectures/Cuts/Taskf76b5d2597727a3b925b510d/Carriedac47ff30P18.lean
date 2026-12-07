import Conjectures.Cuts.Taskf76b5d2597727a3b925b510d.Carriedac47ff30P17

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3c, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3c, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


def mulLowPref (n wA wB : ℕ) : ℕ :=
  truncLow24S n wA * truncLow24S n wB

theorem truncLow24S_mulLowPref (n L0 wA wB : ℕ) (hn : n ≤ L0) :
    truncLow24S n (mulLowPref n wA wB) = truncLow24S n (mulLowN L0 wA wB) := by
  unfold mulLowPref mulLowN
  simp only [truncLow24S_eq_mod, Nat.one_shiftLeft]
  have hdvd : 2 ^ (24 * n) ∣ 2 ^ (24 * L0) := Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left 24 hn)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact (Nat.mul_mod wA wB (2 ^ (24 * n))).symm

def sumEvenOdd48Bind (m24 acc1 acc2 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc1, acc2)
  | w :: ws =>
    bindNat w fun wv =>
    bindNat (acc1 + (wv &&& m24)) fun a1 =>
    bindNat (acc2 + ((wv >>> 24) &&& m24)) fun a2 =>
    sumEvenOdd48Bind m24 a1 a2 ws

theorem sumEvenOdd48Bind_eq (m24 : ℕ) (ws : List ℕ) (a1 a2 : ℕ) :
    sumEvenOdd48Bind m24 a1 a2 ws =
      (a1 + (sumEvenOdd48 m24 ws).1, a2 + (sumEvenOdd48 m24 ws).2) := by
  induction ws generalizing a1 a2 with
  | nil => simp [sumEvenOdd48Bind, sumEvenOdd48]
  | cons w ws ih =>
    simp only [sumEvenOdd48Bind, sumEvenOdd48, bindNat_eq]
    rw [ih]; exact Prod.ext (by omega) (by omega)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b11_56 : {v : Bool × ℕ // v = seqVal2 f3_b11_hi.val (mul24SafePref (167 * 32768) cachedM24_167.val f2_5 baseData.h1_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b11_65 : {v : Bool × ℕ // v = seqVal2 f3_b11_56.val (mul24SafePref (167 * 32768) cachedM24_167.val f2_6 baseData.h1_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b11_loA : {v : ℕ × ℕ // v = seqVal2 f3_b11_65.val (sumEvenOdd48Bind cachedM24_167.val 0 0 [mulLowPref (167 * 65536) f2_1 baseData.h1_10, mulLowPref (167 * 65536) f2_2 baseData.h1_9, mulLowPref (167 * 65536) f2_3 baseData.h1_8, mulLowPref (167 * 65536) f2_4 baseData.h1_7, f3_b11_56.val.2])} := by refine ⟨?v, ?c⟩; case c => reduce; rfl



end Mac47.Exec2
end
