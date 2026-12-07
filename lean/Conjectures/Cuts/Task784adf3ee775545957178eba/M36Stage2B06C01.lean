import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M34Stage2B05C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M35Stage2B05C02

noncomputable section

namespace T784G4.Stage2
section Band2SoundB1
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand2_k2_sound (hok : computeBand2_k2.ok = true) :
    S2B2C4Spec 2 computeBand2_k2 := by
  refine computeBand2_k2_elim (fun k2 => k2.ok = true → S2B2C4Spec 2 k2) ?_ hok
  intro m0 m1 m2 m3 m4 m5 a2_1 a2_2a a2_2 a2_3a a2_3b a2_3
    hm0 hm1 hm2 hm3 hm4 hm5 ha1 ha2a ha2 ha3a ha3b ha3 hok_in
  exact computeBand2_k2_sound_aux c2h1_48_0 c2h1_48_1 c2h1_48_2 c2h1_48_3
    b2_c2h1_48_0_word b2_c2h1_48_1_word b2_c2h1_48_2_word b2_c2h1_48_3_word
    m0 m1 m2 m3 m4 m5 a2_1 a2_2a a2_2 a2_3a a2_3b a2_3
    hm0 hm1 hm2 hm3 hm4 hm5 ha1 ha2a ha2 ha3a ha3b ha3 hok_in

theorem computeBand2_k4_sound (k2 : S2B2C4) (hk2 : S2B2C4Spec 2 k2)
    (hok : (computeBand2_k4 k2).ok = true) :
    S2B2C4Spec 4 (computeBand2_k4 k2) := by
  refine computeBand2_k4_elim k2 (fun k4 => k4.ok = true → S2B2C4Spec 4 k4) ?_ hok
  intro m6 m7 m8 m9 m10 m11 a4_1 a4_2a a4_2 a4_3a a4_3b a4_3
    hm6 hm7 hm8 hm9 hm10 hm11 ha1 ha2a ha2 ha3a ha3b ha3 hok_in
  exact computeBand2_k4_sound_aux k2 hk2 m6 m7 m8 m9 m10 m11 a4_1 a4_2a a4_2 a4_3a a4_3b a4_3
    hm6 hm7 hm8 hm9 hm10 hm11 ha1 ha2a ha2 ha3a ha3b ha3 hok_in

end Band2SoundB1
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand2_packBase_sound (k4 : S2B2C4) (k5 : S2B2K5) (okPrev : Bool)
    (pre4 pre5 w4Raw w5Raw : ℕ) (w4c w5c : Bool × ℕ) (b4 b5 : ℕ)
    (hk4 : S2B2C4Spec 4 k4) (hk5 : S2B2K5Spec k5) (_hokPrev : okPrev = true)
    (hpre4 : pre4 = Nat.sub winOff4 (Nat.mul 2 L2h))
    (hpre5 : pre5 = Nat.sub winOff5 (Nat.mul 2 L2h))
    (hw4r : w4Raw = slice2ChunksW 48 L2h pre4 winLen2 k4.c2 k4.c3)
    (hw5r : w5Raw = slice2ChunksW 48 L2h pre5 winLen2 k5.c5_2 0)
    (hw4c : w4c = packWin16 48 36 8 true winLen2 w4Raw)
    (hw5c : w5c = packWin16 48 36 12 false winLen2 w5Raw)
    (hb4_eq : b4 = computeBand2_b4 k4 pre4 w4c.2)
    (hb5_eq : b5 = computeBand2_b5 k4 k5 pre5 w5c.2)
    (hok : (okPrev && w4c.1 && w5c.1) = true) :
    Band2Sound { ok2 := okPrev && w4c.1 && w5c.1, base2 := (b5 : ℤ) - (b4 : ℤ), w4 := w4c.2, w5 := w5c.2 } := by
  have hpre4_le : 2 * L2h ≤ winOff4 := by decide
  have hpre5_le : 2 * L2h ≤ winOff5 := by decide
  have hpre4_sub : pre4 = winOff4 - 2 * L2h := hpre4
  have hpre5_sub : pre5 = winOff5 - 2 * L2h := hpre5
  have ⟨hok0, hw5_ok⟩ := b2_and hok
  have ⟨_, hw4_ok⟩ := b2_and hok0
  rcases hk4 with ⟨h40, h41, h42, h43, hc4_0, hc4_1, hc4_2, hc4_3⟩
  rcases hk5 with ⟨h51_lt, hc5_1, h52_lt, hc5_2⟩
  have hpre4_add : pre4 + winLen2 ≤ L2h + 110 * R := hpre4_sub.symm ▸ b2_pre4_add
  have hpre5_add : pre5 + winLen2 ≤ 166 * R := hpre5_sub.symm ▸ b2_pre5_add
  have hw4_raw : w4Raw = word (2 ^ 48) winLen2 (fun c => fk2 Stage1.splitMap 4 (winOff4 + c)) := by
    rw [hw4r, slice2ChunksW_sound 48 L2h (110 * R) pre4 winLen2 (hpre4_sub.symm ▸ b2_pre4_le_L2h) hpre4_add _ _
      h42 h43 k4.c2 k4.c3 hc4_2 hc4_3]
    apply word_congr; intro c _; unfold fk2
    split_ifs with hlt <;> exact congrArg (fun k => (poly2 Stage1.splitMap ^ 4).coeff k) (by omega)
  have hw4 := packWin16_sound 48 36 8 true winLen2 winLen2 (by norm_num) (by norm_num) (by norm_num)
    (le_refl _) (by decide) _ (fun c hc => by
      unfold fk2
      by_cases hlt : pre4 + c < L2h
      · have := h42 (pre4 + c) hlt
        rwa [show 2 * L2h + (pre4 + c) = winOff4 + c by omega] at this
      · have := h43 (pre4 + c - L2h) (by omega)
        rwa [show 3 * L2h + (pre4 + c - L2h) = winOff4 + c by omega] at this)
    w4Raw hw4_raw (hw4c ▸ hw4_ok)
  rw [← hw4c] at hw4
  have hw5_raw : w5Raw = word (2 ^ 48) winLen2 (fun c => fk2 Stage1.splitMap 5 (winOff5 + c)) := by
    have hble : Nat.ble (Nat.add pre5 winLen2) L2h = true := hpre5_sub.symm ▸ b2_pre5_ble_L2h
    have hble' : Nat.ble (Nat.add pre5 winLen2) (166 * R) = true := hpre5_sub.symm ▸ b2_pre5_ble_166
    have heq_sl : w5Raw = slice2ChunksW 48 (166 * R) pre5 winLen2 k5.c5_2 0 := by
      rw [hw5r]; unfold slice2ChunksW; simp only [hble, hble', ↓reduceIte]
    rw [heq_sl, slice2ChunksW_sound 48 (166 * R) 0 pre5 winLen2 (hpre5_sub.symm ▸ b2_pre5_le_166) hpre5_add _ (fun _ => 0)
      h52_lt (fun _ h => by omega) k5.c5_2 0 hc5_2 (by unfold T784G4.Stage2.MulCert.word; simp)]
    apply word_congr; intro c hc
    have hlt : pre5 + c < 166 * R := by omega
    rw [ite_eq_left hlt]; exact congrArg (fk2 Stage1.splitMap 5) (by omega)
  have hw5 := packWin16_sound 48 36 12 false winLen2 winLen2 (by norm_num) (by norm_num) (by norm_num)
    (le_refl _) (by decide) _ (fun c hc => by
      have hlt : pre5 + c < 166 * R := by omega
      have := h52_lt (pre5 + c) hlt
      rwa [show 2 * L2h + (pre5 + c) = winOff5 + c by omega] at this)
    w5Raw hw5_raw (hw5c ▸ hw5_ok)
  rw [← hw5c] at hw5
  have hb4 := computeBand2_b4_ge k4 w4c.2 h40 h41 h42 hc4_0 hc4_1 hc4_2 hw4
  rw [← hpre4, ← hb4_eq] at hb4
  have hb5 := computeBand2_b5_le k4 k5 w5c.2 h40 hc4_0 h51_lt hc5_1 h52_lt hc5_2 (fun c hc => (hw5 c hc).1)
  rw [← hpre5, ← hb5_eq] at hb5
  refine ⟨fun c hc => by simpa [pShift4] using hw4 c hc,
          fun c hc => by simpa [pShift5] using hw5 c hc, ?_⟩
  push_cast
  linarith [hb4, hb5]

theorem computeBand2_sound (hok : computeBand2.ok2 = true) : Band2Sound computeBand2 := by
  refine computeBand2_elim (fun out => out.ok2 = true → Band2Sound out) ?_ hok
  intro k2 k4 k5 pre4 pre5 w4Raw w5Raw w4c w5c b4 b5
    hk2_eq hk4_eq hk5_eq hpre4 hpre5 hw4r hw5r hw4c hw5c hb4_eq hb5_eq hok_out
  have ⟨h_1234, _⟩ := b2_and hok_out
  have ⟨h_123, _⟩ := b2_and h_1234
  have ⟨h_12, hk5_ok⟩ := b2_and h_123
  have ⟨hk2_ok, hk4_ok⟩ := b2_and h_12
  have hk2 := hk2_eq ▸ computeBand2_k2_sound (hk2_eq ▸ hk2_ok)
  have hk4 := hk4_eq ▸ computeBand2_k4_sound k2 hk2 (hk4_eq ▸ hk4_ok)
  have hk5 := hk5_eq ▸ computeBand2_k5_sound k4 hk4 (hk5_eq ▸ hk5_ok)
  exact computeBand2_packBase_sound k4 k5 (k2.ok && k4.ok && k5.ok) pre4 pre5 w4Raw w5Raw w4c w5c b4 b5
    hk4 hk5 h_123 hpre4 hpre5 hw4r hw5r hw4c hw5c hb4_eq hb5_eq hok_out

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2CSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_k2_soundP (P : ℕ[X])
    (hdeg : ∀ j, 6 * L1h ≤ j → P.coeff j = 0)
    (hmA : computeBand1_m2A.ok = true → M2ASpecP P computeBand1_m2A)
    (hmB : computeBand1_m2B.ok = true → M2BSpecP P computeBand1_m2B)
    (hok : computeBand1_k2.ok = true) :
    let h2 := computeBand1_k2
    (∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36) ∧
    (∀ i < 353 * R, (P ^ 2).coeff (7 * L1h + i) < 2 ^ 36) ∧
    h2.h0 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i) ∧
    h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)) ∧
    h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)) ∧
    h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)) ∧
    h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)) ∧
    h2.h5 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)) ∧
    h2.h6 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)) ∧
    h2.h7 = word (2 ^ 36) (353 * R) (fun i => (P ^ 2).coeff (7 * L1h + i)) := by
  revert hok
  refine computeBand1_k2_elim (fun h2 => h2.ok = true →
    (∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36) ∧
    (∀ i < 353 * R, (P ^ 2).coeff (7 * L1h + i) < 2 ^ 36) ∧
    h2.h0 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i) ∧
    h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)) ∧
    h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)) ∧
    h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)) ∧
    h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)) ∧
    h2.h5 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)) ∧
    h2.h6 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)) ∧
    h2.h7 = word (2 ^ 36) (353 * R) (fun i => (P ^ 2).coeff (7 * L1h + i))) ?_
  intro a b lo hi ha hb hlo hhi hok'
  have ⟨kA, kB, kLo, kHi⟩ := b1_and4 hok'
  have ha' := ha ▸ hmA (ha ▸ kA)
  have hb' := hb ▸ hmB (hb ▸ kB)
  have hlo' := computeBand1_h2Lo_soundP P a b ha' hb' (hlo ▸ kLo)
  have hhi' := computeBand1_h2Hi_soundP P hdeg a b ha' hb' (hhi ▸ kHi)
  rw [← hlo] at hlo'; rw [← hhi] at hhi'
  obtain ⟨hlo_lt, hw0, hw1, hw2, hw3, hw4⟩ := hlo'
  obtain ⟨h5_lt, h6_lt, h7_lt, hw5, hw6, hw7⟩ := hhi'
  refine ⟨fun c hc i hi => ?_, h7_lt, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
  by_cases hc5 : c < 5
  · exact hlo_lt c hc5 i hi
  · interval_cases c
    · exact h5_lt i hi
    · exact h6_lt i hi

theorem computeBand1_k2_sound (hok : computeBand1_k2.ok = true) :
    let sm := T784G4.Stage1.splitMap
    let h2 := computeBand1_k2
    (∀ c < 7, ∀ i < L1h, fk1 sm 2 (c * L1h + i) < 2 ^ 36) ∧
    (∀ i < 353 * R, fk1 sm 2 (7 * L1h + i) < 2 ^ 36) ∧
    h2.h0 = word (2 ^ 36) L1h (fun i => fk1 sm 2 i) ∧
    h2.h1 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (L1h + i)) ∧
    h2.h2 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (2 * L1h + i)) ∧
    h2.h3 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (3 * L1h + i)) ∧
    h2.h4 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (4 * L1h + i)) ∧
    h2.h5 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (5 * L1h + i)) ∧
    h2.h6 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (6 * L1h + i)) ∧
    h2.h7 = word (2 ^ 36) (353 * R) (fun i => fk1 sm 2 (7 * L1h + i)) := by
  have hdeg : ∀ j, 6 * L1h ≤ j → (poly1 T784G4.Stage1.splitMap).coeff j = 0 := fun j hj => by
    rw [b1_poly1_coeff_eq]
    exact T784G4.Stage1.splitMap.h1_zero j (by have : lenB = 6 * L1h := (by decide); omega)
  obtain ⟨hc, h7, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := computeBand1_k2_soundP
    (poly1 T784G4.Stage1.splitMap) hdeg computeBand1_m2A_sound computeBand1_m2B_sound hok
  have hfk : ∀ j, fk1 T784G4.Stage1.splitMap 2 j = ((poly1 T784G4.Stage1.splitMap) ^ 2).coeff j := fun _ => by
    unfold fk1; rfl
  refine ⟨fun c hci i hi => by rw [hfk]; exact hc c hci i hi,
    fun i hi => by rw [hfk]; exact h7 i hi,
    by rw [hw0]; apply word_congr; intro i _; exact (hfk i).symm,
    by rw [hw1]; apply word_congr; intro i _; exact (hfk _).symm,
    by rw [hw2]; apply word_congr; intro i _; exact (hfk _).symm,
    by rw [hw3]; apply word_congr; intro i _; exact (hfk _).symm,
    by rw [hw4]; apply word_congr; intro i _; exact (hfk _).symm,
    by rw [hw5]; apply word_congr; intro i _; exact (hfk _).symm,
    by rw [hw6]; apply word_congr; intro i _; exact (hfk _).symm,
    by rw [hw7]; apply word_congr; intro i _; exact (hfk _).symm⟩

end Band1K2CSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3B2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_coreP (P : ℕ[X]) (sm : SplitMap)
    (hsm : sm = T784G4.Stage1.splitMap)
    (hPdeg : ∀ j, 6 * L1h ≤ j → P.coeff j = 0)
    (hPlt : ∀ c i, P.coeff (c * L1h + i) < 2 ^ 36)
    (hx0 : h1_36_0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : h1_36_1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : h1_36_2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : h1_36_3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : h1_36_4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : h1_36_5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (hP3 : ∀ j, fk1 sm 3 j = (P ^ 3).coeff j)
    (h2lt_sm : ∀ c < 7, ∀ i < L1h, fk1 sm 2 (c * L1h + i) < 2 ^ 36)
    (h27lt_sm : ∀ i < 353 * R, fk1 sm 2 (7 * L1h + i) < 2 ^ 36)
    (h2ltP : ∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36)
    (h2 : S2B1H2) (m3A : S2B1M3A) (m3B : S2B1M3B)
    (h3_4 h3_5 h3_6 : Bool × ℕ) (pre2 pre3 : ℕ) (w2c w3c : Bool × ℕ) (b1 b2 b3 : ℕ)
    (out : S2Band1Out)
    (hw20_sm : h2.h0 = word (2 ^ 36) L1h (fun i => fk1 sm 2 i))
    (hw21_sm : h2.h1 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (L1h + i)))
    (hw22_sm : h2.h2 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (2 * L1h + i)))
    (hw23_sm : h2.h3 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (3 * L1h + i)))
    (hw24_sm : h2.h4 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (4 * L1h + i)))
    (hw25_sm : h2.h5 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (5 * L1h + i)))
    (hw26_sm : h2.h6 = word (2 ^ 36) L1h (fun i => fk1 sm 2 (6 * L1h + i)))
    (hw27_sm : h2.h7 = word (2 ^ 36) (353 * R) (fun i => fk1 sm 2 (7 * L1h + i)))
    (hw20 : h2.h0 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i))
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)))
    (hw24 : h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)))
    (hw25 : h2.h5 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)))
    (hw26 : h2.h6 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)))
    (hm3A_def : m3A = computeBand1_m3A h2)
    (hm3B_def : m3B = computeBand1_m3B h2)
    (hh34_def : h3_4 = computeBand1_h3_4 m3A)
    (hh35_def : h3_5 = computeBand1_h3_5 m3A m3B)
    (hh36_def : h3_6 = computeBand1_h3_6 m3A m3B)
    (hpre2_def : pre2 = Nat.sub winOff2 (Nat.mul 7 L1h))
    (hpre3_def : pre3 = Nat.sub winOff3 (Nat.mul 5 L1h))
    (hw2c_def : w2c = packWin16 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0))
    (hw3c_def : w3c = packWin16 36 36 0 false winLen1 (slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2))
    (hb1_def : b1 = Nat.shiftRight
      (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
        (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17)
    (hb2_def : b2 = computeBand1_b2 h2 pre2 w2c.2)
    (hb3_def : b3 = computeBand1_b3 h2 h3_4.2 h3_5.2 pre3 w3c.2)
    (hout : out = { ok1 := h2.ok && m3A.ok && m3B.ok && h3_4.1 && h3_5.1 && h3_6.1 && w2c.1 && w3c.1
                    base1 := (b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ)
                    w2 := w2c.2, w3 := w3c.2 })
    (hok : out.ok1 = true) :
    Band1Sound out := by
  subst hsm
  rw [hout] at hok ⊢
  have ⟨hok_h2, hmAok, hmBok, h34ok, h35ok, h36ok, hw2ok, hw3ok⟩ := b1_and8 hok
  have hok_m3A : (computeBand1_m3A h2).ok = true := by rw [← hm3A_def]; exact hmAok
  have hm3A := computeBand1_m3A_soundP P h2 h2ltP hw20 hw21 hw22 hw23 hw24 hPlt hx0 hx1 hx2 hx3 hx4 hx5 hok_m3A
  rw [← hm3A_def] at hm3A
  have hok_m3B : (computeBand1_m3B h2).ok = true := by rw [← hm3B_def]; exact hmBok
  have hm3B := computeBand1_m3B_soundP P h2 h2ltP hw21 hw22 hw23 hw24 hw25 hw26 hPlt hx0 hx1 hx2 hx3 hx4 hx5 hok_m3B
  rw [← hm3B_def] at hm3B
  have hok_34 : (computeBand1_h3_4 m3A).1 = true := by rw [← hh34_def]; exact h34ok
  obtain ⟨h34lt, hw34⟩ := computeBand1_h3_4_soundP P m3A hm3A hok_34
  rw [← hh34_def] at hw34
  have hok_35 : (computeBand1_h3_5 m3A m3B).1 = true := by rw [← hh35_def]; exact h35ok
  obtain ⟨h35lt, hw35⟩ := computeBand1_h3_5_soundP P m3A m3B hm3A hm3B hok_35
  rw [← hh35_def] at hw35
  have hok_36 : (computeBand1_h3_6 m3A m3B).1 = true := by rw [← hh36_def]; exact h36ok
  obtain ⟨h36lt, hw36⟩ := computeBand1_h3_6_soundP P hPdeg m3A m3B hm3A hm3B hok_36
  rw [← hh36_def] at hw36
  have h7L : 7 * L1h ≤ winOff2 := by decide
  have h2le : pre2 + winLen1 ≤ 353 * R := by rw [hpre2_def]; decide
  have h0_word : (0 : ℕ) = word (2 ^ 36) 0 (fun _ => 0) := by
    unfold T784G4.Stage2.MulCert.word
    simp only [Finset.range_zero, Finset.sum_empty]
  have hw2_raw : slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0 =
      word (2 ^ 36) winLen1 (fun c => fk1 T784G4.Stage1.splitMap 2 (winOff2 + c)) := by
    have hrem : L2rem1 = 353 * R := by decide
    rw [hrem, slice2ChunksW_sound 36 (353 * R) 0 pre2 winLen1 (by rw [hpre2_def]; decide) (by rw [hpre2_def]; decide) _ (fun _ => 0)
      h27lt_sm (fun _ h => False.elim (Nat.not_lt_zero _ h)) h2.h7 0 hw27_sm h0_word]
    apply word_congr; intro c hc
    have hlt : pre2 + c < 353 * R := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc pre2) h2le
    rw [ite_eq_left hlt, hpre2_def]; exact congrArg (fk1 T784G4.Stage1.splitMap 2) (add_assoc_sub_ok 7 L1h winOff2 c h7L)
  have hok_w2 : (packWin16 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0)).1 = true := by
    rw [← hw2c_def]; exact hw2ok
  have hw2 := packWin16_sound 36 32 0 true winLen1 winLen1 (by norm_num) (by norm_num) (by norm_num)
    (le_refl _) (by decide) _ (fun c hc => by
      have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc pre2) h2le
      have hbd := h27lt_sm (pre2 + c) hlt
      have heq : 7 * L1h + (pre2 + c) = winOff2 + c := by
        rw [hpre2_def]; exact add_assoc_sub_ok 7 L1h winOff2 c h7L
      rwa [heq] at hbd)
    _ hw2_raw hok_w2
  rw [← hw2c_def] at hw2
  have h5L : 5 * L1h ≤ winOff3 := by decide
  have h3le : pre3 + winLen1 ≤ L1h + 234 * R := by rw [hpre3_def]; decide
  have hw3_raw : slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2 =
      word (2 ^ 36) winLen1 (fun c => fk1 T784G4.Stage1.splitMap 3 (winOff3 + c)) := by
    rw [slice2ChunksW_sound 36 L1h (234 * R) pre3 winLen1 (by rw [hpre3_def]; decide) (by rw [hpre3_def]; decide) _ _ h35lt h36lt h3_5.2 h3_6.2 hw35 hw36]
    apply word_congr; intro c hc
    split_ifs with hlt
    · rw [hP3 (winOff3 + c), hpre3_def]; exact congrArg (fun k => (P ^ 3).coeff k) (add_assoc_sub_ok 5 L1h winOff3 c h5L)
    · rw [hpre3_def] at hlt ⊢; rw [hP3 (winOff3 + c)]; exact congrArg (fun k => (P ^ 3).coeff k) (add_assoc_sub6_ok L1h winOff3 c h5L (Nat.le_of_not_lt hlt))
  have hok_w3 : (packWin16 36 36 0 false winLen1 (slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2)).1 = true := by
    rw [← hw3c_def]; exact hw3ok
  have hw3 := packWin16_sound 36 36 0 false winLen1 winLen1 (by norm_num) (by norm_num) (by norm_num)
    (le_refl _) (by decide) _ (fun c hc => by
      by_cases hlt : pre3 + c < L1h
      · have hbd := h35lt (pre3 + c) hlt
        have heq : 5 * L1h + (pre3 + c) = winOff3 + c := by
          rw [hpre3_def]; exact add_assoc_sub_ok 5 L1h winOff3 c h5L
        rw [hP3, ← heq]; exact hbd
      · have hbd := h36lt (pre3 + c - L1h) (by
          have h1 : pre3 + c < L1h + 234 * R := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc pre3) h3le
          exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) h1)
        have heq : 6 * L1h + (pre3 + c - L1h) = winOff3 + c := by
          have hle := Nat.le_of_not_lt hlt
          rw [hpre3_def] at hle ⊢
          exact add_assoc_sub6_ok L1h winOff3 c h5L hle
        rw [hP3, ← heq]; exact hbd)
    _ hw3_raw hok_w3
  rw [← hw3c_def] at hw3
  have hb1 := b1_k1_le T784G4.Stage1.splitMap T784G4.Stage1.baseData.P1 T784G4.Stage1.baseData.Q1
    T784G4.Stage1.baseData_valid.2.2.2.1 T784G4.Stage1.baseData_valid.2.2.2.2.1
  rw [← hb1_def] at hb1
  have hb2 := computeBand1_b2_ge h2 w2c.2 h2lt_sm h27lt_sm hw20_sm hw21_sm hw22_sm hw23_sm hw24_sm hw25_sm hw26_sm hw27_sm hw2
  rw [← hpre2_def, ← hb2_def] at hb2
  have hb3 := computeBand1_b3_leP P T784G4.Stage1.splitMap hP3 h2 h3_4.2 h3_5.2 w3c.2
    h2ltP hw20 hw21 hw22 hw23 hPlt hx0 hx1 hx2 hx3 h34lt hw34 h35lt hw35 (fun c hc => (hw3 c hc).1)
  rw [← hpre3_def, ← hb3_def] at hb3
  unfold Band1Sound
  refine ⟨fun c hc => by simpa [pShift2] using hw2 c hc,
          fun c hc => by simpa [pShift3] using hw3 c hc, ?_⟩
  change (((b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ) : ℤ) : ℝ) ≤
    (cK 1 : ℝ) * mainK1 T784G4.Stage1.splitMap +
    (cK 3 : ℝ) * mainOddK T784G4.Stage1.splitMap 3 jMin -
    (cK 2 : ℝ) * mainEvenK T784G4.Stage1.splitMap 2 jMin
  push_cast
  linarith [hb1, hb2, hb3]

theorem computeBand1_sound (hok : computeBand1.ok1 = true) : Band1Sound computeBand1 := by
  revert hok
  refine computeBand1_elim (fun out => out.ok1 = true → Band1Sound out) ?_
  intro h2 m3A m3B h3_4 h3_5 h3_6 pre2 pre3 w2c w3c b1 b2 b3
    hh2 hm3A hm3B hh34 hh35 hh36 hpre2 hpre3 hw2c hw3c hb1 hb2 hb3 hok'
  have hok_h2 : computeBand1_k2.ok = true := by
    rw [← hh2]; exact (b1_and8 hok').1
  obtain ⟨h2lt_sm, h27lt_sm, hw20_sm, hw21_sm, hw22_sm, hw23_sm, hw24_sm, hw25_sm, hw26_sm, hw27_sm⟩ :=
    computeBand1_k2_sound hok_h2
  have hPdeg : ∀ j, 6 * L1h ≤ j → (poly1 T784G4.Stage1.splitMap).coeff j = 0 := fun j hj => by
    rw [b1_poly1_coeff_eq]
    exact T784G4.Stage1.splitMap.h1_zero j (by have : lenB = 6 * L1h := (by decide); omega)
  have hfk2 : ∀ j, fk1 T784G4.Stage1.splitMap 2 j = ((poly1 T784G4.Stage1.splitMap) ^ 2).coeff j := fun _ => by
    unfold fk1; rfl
  have hfk3 : ∀ j, fk1 T784G4.Stage1.splitMap 3 j = ((poly1 T784G4.Stage1.splitMap) ^ 3).coeff j := fun _ => by
    unfold fk1; rfl
  rw [← hh2] at hw20_sm hw21_sm hw22_sm hw23_sm hw24_sm hw25_sm hw26_sm hw27_sm
  exact computeBand1_coreP (poly1 T784G4.Stage1.splitMap) T784G4.Stage1.splitMap rfl hPdeg h1_36_lt
    h1_36_0_word h1_36_1_word h1_36_2_word h1_36_3_word h1_36_4_word h1_36_5_word
    hfk3 h2lt_sm h27lt_sm
    (fun c hc i hi => by rw [← hfk2]; exact h2lt_sm c hc i hi)
    h2 m3A m3B h3_4 h3_5 h3_6 pre2 pre3 w2c w3c b1 b2 b3 _
    hw20_sm hw21_sm hw22_sm hw23_sm hw24_sm hw25_sm hw26_sm hw27_sm
    (by rw [hw20_sm]; apply word_congr; intro i _; exact hfk2 _)
    (by rw [hw21_sm]; apply word_congr; intro i _; exact hfk2 _)
    (by rw [hw22_sm]; apply word_congr; intro i _; exact hfk2 _)
    (by rw [hw23_sm]; apply word_congr; intro i _; exact hfk2 _)
    (by rw [hw24_sm]; apply word_congr; intro i _; exact hfk2 _)
    (by rw [hw25_sm]; apply word_congr; intro i _; exact hfk2 _)
    (by rw [hw26_sm]; apply word_congr; intro i _; exact hfk2 _)
    hm3A hm3B hh34 hh35 hh36 hpre2 hpre3 hw2c hw3c hb1 hb2 hb3 rfl hok'

end Band1K3B2
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepB1
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem buildDeltaBlkReal_step_sound (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (hb1 : Band1Sound b1) (hb2 : Band2Sound b2) (hb4 : Band4Sound b4)
    (b : ℕ) (hb : b < nStreamBlks) (hok : (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).1 = true) :
    ∀ u < streamBlk, streamBlk * b + u < nGrid →
      ∃ oddU evenU : ℕ,
        lane deltaBits u (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).2 = 2 ^ 59 + oddU - evenU ∧
        evenU ≤ 2 ^ 59 + oddU ∧ 2 ^ 59 + oddU - evenU < 2 ^ 60 ∧
        ((oddU : ℝ) - (evenU : ℝ)) ≤
          (mainTotalScaled T784G4.Stage1.splitMap (gridU (streamBlk * b + u + 1)) -
            (scalarPenAt b1 b2 b4 (gridU (streamBlk * b + u + 1)) : ℝ)) -
          (mainTotalScaled T784G4.Stage1.splitMap (gridU (streamBlk * b + u)) -
            (scalarPenAt b1 b2 b4 (gridU (streamBlk * b + u)) : ℝ)) := by
  intro u hu hgrid
  set w := buildDeltaWins mkS2FusionCtx b1 b2 b4 b
  set p := buildDeltaPrevs b1 b2 b4 b
  set oddMain := buildDeltaOddMain mkS2FusionCtx b1 b2 b4 w p
  set evenMain := buildDeltaEvenMain mkS2FusionCtx b1 b2 b4 w p
  set penCur := buildDeltaPenCur mkS2FusionCtx b1 b2 b4 w p
  set penNext := shiftNext1_96 (scalarPenAt b1 b2 b4 (Nat.add w.U0 65536)) penCur
  set oddRaw := Nat.add oddMain penCur
  set evenRaw := Nat.add evenMain penNext
  change (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).1 = true at hok
  change ∃ oddU evenU : ℕ, lane deltaBits u (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).2 = _ ∧ _
  have hact := finalizeDeltaBlk_lane_active b oddRaw evenRaw hok u hu hgrid
  refine ⟨lane 96 u oddRaw, lane 96 u evenRaw, hact.1, hact.2.1, hact.2.2, ?_⟩
  have hU0_eq : w.U0 = jMin + 65536 * b := by dsimp only [w]; unfold buildDeltaWins; extract_lets; rfl
  have hU0_hi : w.U0 + 65536 ≤ 137390000 := by rw [hU0_eq]; exact blk_U0_hi b hb
  have hodd := blk_odd_steps_bound b1 b2 b4 hb1 hb2 hb4 b u hb hu hgrid
  have heven := blk_even_steps_bound b1 b2 b4 hb1 hb2 hb4 b u hb hu hgrid
  have hpenCur_w : penCur = word (2 ^ 96) 65536 (fun i => scalarPenAt b1 b2 b4 (w.U0 + i)) :=
    blk_penCur_eq b1 b2 b4 b hb
  have hpenNext_w : penNext = word (2 ^ 96) 65536 (fun i => scalarPenAt b1 b2 b4 (w.U0 + i + 1)) := by
    dsimp [penNext]; rw [hpenCur_w]; unfold shiftNext1_96
    have hn_lt : scalarPenAt b1 b2 b4 (w.U0 + 65536) < 2 ^ 96 :=
      (scalarPenAt_lt94 b1 b2 b4 (w.U0 + 65536) hU0_hi).trans (by norm_num)
    have hn1 : scalarPenAt b1 b2 b4 (Nat.add w.U0 65536) =
        word (2 ^ 96) 1 (fun _ => scalarPenAt b1 b2 b4 (w.U0 + 65536)) := by
      have hp1 : packSeq96 (fun _ => scalarPenAt b1 b2 b4 (w.U0 + 65536)) 0 1 = scalarPenAt b1 b2 b4 (w.U0 + 65536) := by simp [packSeq96]
      have hp2 := packSeq96_sound (fun _ => scalarPenAt b1 b2 b4 (w.U0 + 65536)) 0 1 (fun _ _ => hn_lt)
      rw [hp1] at hp2; exact hp2
    rw [hn1, shiftNextK_96_sound 1 (by norm_num) _ _ (fun _ _ => hn_lt)
      (fun i hi => (scalarPenAt_lt94 b1 b2 b4 (w.U0 + i) (by omega)).trans (by norm_num))]
    apply word_congr; intro i hi
    split_ifs with hlt <;> exact congrArg (scalarPenAt b1 b2 b4) (by omega)
  rcases hodd.2 with ⟨fO, hfOw, hfOlt⟩
  rcases heven.2 with ⟨fE, hfEw, hfElt⟩
  have hoddRaw_l : lane 96 u oddRaw = lane 96 u oddMain + scalarPenAt b1 b2 b4 (w.U0 + u) := by
    change lane 96 u (oddMain + penCur) = _
    rw [lane96_add_eq u oddMain penCur fO _ hu hfOw hpenCur_w
      (fun i hi => by have := hfOlt i hi; have := scalarPenAt_lt94 b1 b2 b4 (w.U0 + i) (by omega); omega),
      hpenCur_w, lane_word 96 65536 _ (fun i hi => (scalarPenAt_lt94 b1 b2 b4 (w.U0 + i) (by omega)).trans (by norm_num)) hu]
  have hevenRaw_l : lane 96 u evenRaw = lane 96 u evenMain + scalarPenAt b1 b2 b4 (w.U0 + u + 1) := by
    change lane 96 u (evenMain + penNext) = _
    rw [lane96_add_eq u evenMain penNext fE _ hu hfEw hpenNext_w
      (fun i hi => by have := hfElt i hi; have := scalarPenAt_lt94 b1 b2 b4 (w.U0 + i + 1) (by omega); omega),
      hpenNext_w, lane_word 96 65536 _ (fun i hi => (scalarPenAt_lt94 b1 b2 b4 (w.U0 + i + 1) (by omega)).trans (by norm_num)) hu]
  rw [hoddRaw_l, hevenRaw_l]
  have hgu : gridU (streamBlk * b + u) = w.U0 + u := by unfold gridU gStep streamBlk; rw [hU0_eq]; omega
  have hgu1 : gridU (streamBlk * b + u + 1) = w.U0 + u + 1 := by unfold gridU gStep streamBlk; rw [hU0_eq]; omega
  rw [hgu, hgu1]; unfold mainTotalScaled; push_cast; linarith [hodd.1, heven.1]

end TeleStepB1
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section TeleMain
open Finset T784G4.Const T784G4.Spec T784G4.Stage2.FusionBridge
open scoped BigOperators
theorem shortAt_le_shortRampSum (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (hb1 : Band1Sound b1) (hb2 : Band2Sound b2) (hb4 : Band4Sound b4)
    (deltaBlks : List ℕ)
    (hblk_eq : ∀ b < nStreamBlks, deltaBlks.getD b 0 = (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).2)
    (hblk_ok : ∀ b < nStreamBlks, (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).1 = true) :
    let baseShort0 : ℤ := b1.base1 + b2.base2 + b4.base4 - (scalarPenAt b1 b2 b4 jMin : ℤ)
    let deltaAt : ℕ → ℕ := fun r => lane deltaBits (r % streamBlk) (deltaBlks.getD (r / streamBlk) 0)
    ∀ r ≤ nGrid,
      ((PowerData.shortAt { baseShort0 := baseShort0, deltaBlks := deltaBlks, deltaAt := deltaAt } r : ℝ) /
        ((commonScale : ℝ) * (M : ℝ))) ≤ shortRampSum (gridU r) := by
  intro baseShort0 deltaAt
  have hstep_all : ∀ v < nGrid,
      ∃ oddU evenU : ℕ,
        deltaAt v = 2 ^ 59 + oddU - evenU ∧
        evenU ≤ 2 ^ 59 + oddU ∧
        2 ^ 59 + oddU - evenU < 2 ^ 60 ∧
        ((oddU : ℝ) - (evenU : ℝ)) ≤
          (mainTotalScaled T784G4.Stage1.splitMap (gridU (v + 1)) -
            (scalarPenAt b1 b2 b4 (gridU (v + 1)) : ℝ)) -
          (mainTotalScaled T784G4.Stage1.splitMap (gridU v) -
            (scalarPenAt b1 b2 b4 (gridU v) : ℝ)) := by
    intro v hv
    set b := v / streamBlk
    set u := v % streamBlk
    have hb : b < nStreamBlks := by
      have : nGrid < nStreamBlks * streamBlk := by decide
      exact Nat.div_lt_of_lt_mul (lt_trans hv this)
    have hu : u < streamBlk := Nat.mod_lt v (by decide)
    have hv_eq : streamBlk * b + u = v := Nat.div_add_mod v streamBlk
    have hst := buildDeltaBlkReal_step_sound b1 b2 b4 hb1 hb2 hb4 b hb (hblk_ok b hb) u hu (by omega)
    dsimp [deltaAt]
    rw [hblk_eq b hb]
    simpa [hv_eq] using hst
  let oddAt : ℕ → ℕ := fun v => if hv : v < nGrid then Classical.choose (hstep_all v hv) else 0
  let evenAt : ℕ → ℕ := fun v => if hv : v < nGrid then Classical.choose (Classical.choose_spec (hstep_all v hv)) else 0
  let R_eff : ℕ → ℝ := fun U =>
    (mainTotalScaled T784G4.Stage1.splitMap U - (scalarPenAt b1 b2 b4 U : ℝ)) / ((commonScale : ℝ) * (M : ℝ))
  have h840M_ne : (840 : ℝ) * (M : ℝ) ≠ 0 := by norm_num [M]
  have hbase : (baseShort0 : ℝ) ≤ (840 * (M : ℝ)) * R_eff (gridU 0) := by
    dsimp [baseShort0, R_eff]
    have hcs : (commonScale : ℝ) = 840 := by norm_num [commonScale]
    have hg0 : gridU 0 = jMin := Nat.add_zero jMin
    rw [hcs, hg0, mul_div_cancel₀ _ h840M_ne]
    push_cast
    unfold mainTotalScaled
    linarith [hb1.2.2, hb2.2.2, hb4.2.2.2]
  have hdelta : ∀ v < nGrid,
      deltaAt v = 2 ^ 59 + oddAt v - evenAt v ∧
      evenAt v ≤ 2 ^ 59 + oddAt v ∧
      2 ^ 59 + oddAt v - evenAt v < 2 ^ 60 := by
    intro v hv
    dsimp [oddAt, evenAt]; rw [dite_eq_left hv, dite_eq_left hv]
    have hspec := Classical.choose_spec (Classical.choose_spec (hstep_all v hv))
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  have hstep : ∀ v < nGrid,
      ((oddAt v : ℝ) - (evenAt v : ℝ)) ≤ (840 * (M : ℝ)) * (R_eff (gridU (v + 1)) - R_eff (gridU v)) := by
    intro v hv
    dsimp [oddAt, evenAt, R_eff]; rw [dite_eq_left hv, dite_eq_left hv]
    have hspec := Classical.choose_spec (Classical.choose_spec (hstep_all v hv))
    have hcs : (commonScale : ℝ) = 840 := by norm_num [commonScale]
    rw [hcs, ← sub_div, mul_div_cancel₀ _ h840M_ne]
    exact hspec.2.2.2
  have hcert : ∀ r ≤ nGrid, R_eff (gridU r) ≤ shortRampSum (gridU r) := by
    intro r hr
    have hU_lo : jMin ≤ gridU r := by unfold gridU; omega
    have hU_hi : gridU r ≤ jMax := by unfold gridU gStep; have : jMin + nGrid = jMax := (by decide); omega
    have hpen := scalarPenAt_ge_penalties b1 b2 b4 hb1 hb2 hb4 (gridU r) hU_lo hU_hi
    have hRle : R_eff (gridU r) ≤ R_cert T784G4.Stage1.splitMap (gridU r) := by
      dsimp [R_eff]; unfold R_cert
      rw [R_cert_scaled_eq_sub]
      have hpos : (0 : ℝ) < (commonScale : ℝ) * (M : ℝ) := by norm_num [commonScale, M]
      rw [div_le_div_iff_of_pos_right hpos]; linarith
    exact hRle.trans (R_cert_le_shortRampSum T784G4.Stage1.splitMap (gridU r) hU_lo)
  have htele := deltaNet_telescope_lower_bound M nGrid (by decide) gridU shortRampSum R_eff
    baseShort0 oddAt evenAt deltaAt hbase hdelta hstep hcert
  intro r hr
  have hres := (htele r hr).2
  have hcs : (commonScale : ℝ) = 840 := by norm_num [commonScale]
  have hsat : PowerData.shortAt { baseShort0 := baseShort0, deltaBlks := deltaBlks, deltaAt := deltaAt } r =
      T784G4.Stage2.FusionBridge.shortAt baseShort0 deltaAt r := by
    unfold PowerData.shortAt T784G4.Stage2.FusionBridge.shortAt deltaBias; rfl
  rw [hsat, hcs]
  exact hres

end TeleMain
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem penOddBand96Fast_eq (shPen slack s w idxBase U0 W win : ℕ)
    (csPos csNeg : List ℕ) (hU0 : 48 ≤ U0) (hpos : csPos.length ≤ 4) (hneg : csNeg.length ≤ 4) :
    penOddBand96Fast mkS2FastCtx shPen slack s w idxBase U0 W win csPos csNeg =
      penOddBand96 mkS2FusionCtx shPen slack s w idxBase U0 W win csPos csNeg := by
  have hU4 : 4 ≤ U0 := Nat.le_trans (by decide) hU0
  unfold penOddBand96Fast penOddBand96
  simp only [swarWNextFast_eq s w idxBase U0 W win csPos hpos,
    swarWPrevFast_eq s w idxBase 4 U0 W win hU4 csNeg 1 (by omega),
    fastRepSlack_eq, fastAddP_eq, fastMaskHiP_eq]
  rfl

theorem penEvenDm96Fast_eq (s w idxBase U0 W win : ℕ) (cs : List ℕ)
    (hU0 : 48 ≤ U0) (hcs : cs.length ≤ 8) :
    penEvenDm96Fast mkS2FastCtx.maskAll s w idxBase U0 W
      (posToC s idxBase (Nat.sub U0 48))
      (sliceWinPos s w idxBase (Nat.sub U0 48) (Nat.sub U0 1) win) cs =
      penEvenDm96 s w idxBase U0 W win cs := by
  unfold penEvenDm96Fast penEvenDm96
  exact swarWPrevFast_eq s w idxBase 48 U0 W win hU0 cs (Nat.sub 6 s)
    (by simp only [nsub_eq]; omega)

theorem penEvenQ84_96Fast_eq (s w idxBase U0 pW W win : ℕ) (hU0 : 48 ≤ U0) :
    penEvenQ84_96Fast mkS2FastCtx.maskAll s w idxBase U0 pW W
      (posToC s idxBase (Nat.sub U0 48))
      (sliceWinPos s w idxBase (Nat.sub U0 48) (Nat.sub U0 1) win)
      (posToC s idxBase (Nat.sub (Nat.add U0 65536) 47))
      (sliceWinPos s w idxBase (Nat.sub (Nat.add U0 65536) 47) (Nat.add U0 65571) win) =
      penEvenQ84_96 s w idxBase U0 pW W win := by
  have h6 : packSeq96
      (fun pos => scalarSumLenWin s w idxBase (posToC s idxBase (Nat.sub U0 48)) 6 pos
        (sliceWinPos s w idxBase (Nat.sub U0 48) (Nat.sub U0 1) win))
      (Nat.sub U0 6) 6 =
      packSeq96 (fun pos => scalarSumLen s w idxBase 6 pos win) (Nat.sub U0 6) 6 :=
    packSeq96_congr _ _ _ 6 fun i hi =>
      let r := sub_sum_range hU0 (a := 6) (b := 48) (len := 6) (k := 6) (by decide) (by decide) (by decide) hi
      scalarSumLenWin_eq s w idxBase _ _ win 6 _ r.1 r.2
  have h12 : packSeq96
      (fun pos => scalarSumLenWin s w idxBase (posToC s idxBase (Nat.sub U0 48)) 12 pos
        (sliceWinPos s w idxBase (Nat.sub U0 48) (Nat.sub U0 1) win))
      (Nat.sub U0 12) 12 =
      packSeq96 (fun pos => scalarSumLen s w idxBase 12 pos win) (Nat.sub U0 12) 12 :=
    packSeq96_congr _ _ _ 12 fun i hi =>
      let r := sub_sum_range hU0 (a := 12) (b := 48) (len := 12) (k := 12) (by decide) (by decide) (by decide) hi
      scalarSumLenWin_eq s w idxBase _ _ win 12 _ r.1 r.2
  have h24 : packSeq96
      (fun pos => scalarSumLenWin s w idxBase (posToC s idxBase (Nat.sub U0 48)) 24 pos
        (sliceWinPos s w idxBase (Nat.sub U0 48) (Nat.sub U0 1) win))
      (Nat.sub U0 24) 24 =
      packSeq96 (fun pos => scalarSumLen s w idxBase 24 pos win) (Nat.sub U0 24) 24 :=
    packSeq96_congr _ _ _ 24 fun i hi =>
      let r := sub_sum_range hU0 (a := 24) (b := 48) (len := 24) (k := 24) (by decide) (by decide) (by decide) hi
      scalarSumLenWin_eq s w idxBase _ _ win 24 _ r.1 r.2
  have h48 : packSeq96
      (fun pos => scalarSumLenWin s w idxBase (posToC s idxBase (Nat.sub (Nat.add U0 65536) 47)) 48 pos
        (sliceWinPos s w idxBase (Nat.sub (Nat.add U0 65536) 47) (Nat.add U0 65571) win))
      (Nat.add U0 65536) 36 =
      packSeq96 (fun pos => scalarSumLen s w idxBase 48 pos win) (Nat.add U0 65536) 36 :=
    packSeq96_congr _ _ _ 36 fun i hi =>
      let r := r_sum_range (U0 := U0) hi
      scalarSumLenWin_eq s w idxBase _ _ win 48 _ r.1 r.2
  unfold penEvenQ84_96Fast penEvenQ84_96
  simp only [h6, h12, h24, h48, shiftPrevK_96_fast_eq, shiftNextK_96_fast_eq]
  rfl

theorem penEvenBand96Fast_eq (qCoeff shPen s w idxBase U0 pW W win : ℕ)
    (cs : List ℕ) (hU0 : 48 ≤ U0) (hcs : cs.length ≤ 8) :
    penEvenBand96Fast mkS2FastCtx qCoeff shPen s w idxBase U0 pW W win cs =
      penEvenBand96 mkS2FusionCtx qCoeff shPen s w idxBase U0 pW W win cs := by
  unfold penEvenBand96Fast penEvenBand96
  simp only [penEvenDm96Fast_eq s w idxBase U0 W win cs hU0 hcs,
    penEvenQ84_96Fast_eq s w idxBase U0 pW W win hU0,
    fastAddP_eq, fastMaskHiP_eq]
  rfl

theorem buildDeltaPenCurFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ)
    (p : S2BlkPrevs) :
    buildDeltaPenCurFast mkS2FastCtx b1 b2 b4 (buildDeltaWins mkS2FusionCtx b1 b2 b4 b) p =
      buildDeltaPenCur mkS2FusionCtx b1 b2 b4 (buildDeltaWins mkS2FusionCtx b1 b2 b4 b) p := by
  have h48 : 48 ≤ (buildDeltaWins mkS2FusionCtx b1 b2 b4 b).U0 := (blk_idx_bounds b).2.2.1
  unfold buildDeltaPenCurFast buildDeltaPenCur
  rw [penEvenBand96Fast_eq 35 8 1 32 _ _ p.p2.1 _ b1.w2 [3, 44] h48 (by decide),
    penOddBand96Fast_eq 12 0 1 36 _ _ _ b1.w3 [43] [5] h48 (by decide) (by decide),
    penEvenBand96Fast_eq 140 12 2 36 _ _ p.p4.1 _ b2.w4 [6, 48, 79, 37] h48 (by decide),
    penOddBand96Fast_eq 13 84 2 36 _ _ _ b2.w5 [36, 78] [49, 7] h48 (by decide) (by decide),
    penEvenBand96Fast_eq 560 14 4 36 _ _ p.p6.1 _ b4.w6 [8, 48, 88, 128, 153, 113, 73, 33] h48 (by decide),
    penOddBand96Fast_eq 16 160 4 32 _ _ _ b4.w7 [32, 72, 112, 152] [129, 89, 49, 9] h48 (by decide) (by decide),
    penEvenBand96Fast_eq 560 16 4 32 136052736 _ p.p8.1 _ b4.w8 [10, 49, 88, 127, 146, 107, 69, 30] h48 (by decide)]

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem expand12to36_L1hFast_eq (x12 : ℕ) :
    expand12to36_L1hFast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
      (onesMask (Nat.mul 36 L1h)) x12 = expand12to36_L1h x12 := by
  unfold expand12to36_L1hFast expand12to36_L1h expandChunked
  dsimp only
  have hraw : concatTree 37748736
      (fun idx => expandLor (mkLorMasks 36 12 20 0)
        (Nat.land (Nat.shiftRight x12 (Nat.mul idx 12582912)) (onesMask 12582912))) 5 0 13 =
      expandChunkedAux 36 12 20 (masks12to36 20) (onesMask 12582912) 12582912 37748736 13 x12 0 0 := by
    rw [concatTree_eq_linAux 37748736 _ 4 0 13 (by norm_num)]
    have h0 := expandChunked_36_eq_linAux x12 13 0 0 0
    have hsh0 : Nat.shiftRight x12 (Nat.mul 0 12582912) = x12 := by
      change x12 >>> 0 = x12
      exact Nat.shiftRight_zero
    rw [hsh0] at h0
    exact h0.symm
  exact congrArg (fun z => Nat.land z (onesMask (Nat.mul 36 L1h))) hraw

theorem h1_36_fast_eq (chunk hiHalf : ℕ) :
    h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
      (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) chunk hiHalf =
      expand12to36_L1h (h1_half12 chunk hiHalf) := by
  unfold h1_36_fast
  rw [h1_half12Fast_eq, expand12to36_L1hFast_eq]

theorem c2h1_chunk48Fast_eq (cIdx : ℕ) :
    c2h1_chunk48Fast (HatBase.rep2T 24 19 (onesMask 12)) (mkLorMasks 48 24 19 0)
      (onesMask (Nat.mul 12 1048576)) (onesMask (Nat.mul 48 L2h))
      T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 cIdx =
    c2h1_chunk48 cIdx := by
  unfold c2h1_chunk48Fast c2h1_chunk48
  dsimp only
  let startFine := Nat.mul (Nat.mul 2 L2h) cIdx
  have hraw : concatTree 25165824
      (c2h1_sub48 (HatBase.rep2T 24 19 (onesMask 12)) (mkLorMasks 48 24 19 0)
        (onesMask (Nat.mul 12 1048576))
        T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
        startFine) 6 0 20 =
      hat2Chunked20Aux (masks12to48 20) (mkHatEvenMask2T 48 19) (mkHatMasks 48 19) 20 startFine 0 0 := by
    rw [concatTree_eq_linAux 25165824 _ 5 0 20 (by norm_num)]
    have h0 := hat2Chunked20Aux_eq_linAux startFine 20 0 0 0
    rw [show Nat.add startFine (Nat.mul 0 1048576) = startFine from Nat.add_zero startFine] at h0
    exact h0.symm
  exact congrArg (fun z => Nat.land z (onesMask (Nat.mul 48 L2h))) hraw

theorem c2h1_0_comp_eq : c2h1_0_comp = c2h1_48_0 := by
  unfold c2h1_0_comp
  rw [c2h1_chunk48Fast_eq]
  delta c2h1_48_0; rfl

theorem c2h1_1_comp_eq : c2h1_1_comp = c2h1_48_1 := by
  unfold c2h1_1_comp
  rw [c2h1_chunk48Fast_eq]
  delta c2h1_48_1; rfl

theorem c2h1_2_comp_eq : c2h1_2_comp = c2h1_48_2 := by
  unfold c2h1_2_comp
  rw [c2h1_chunk48Fast_eq]
  delta c2h1_48_2; rfl

theorem h1_36_0_comp_eq : h1_36_0_comp = h1_36_0 := by
  unfold h1_36_0_comp
  rw [h1_36_fast_eq]
  delta h1_36_0; rfl

theorem h1_36_1_comp_eq : h1_36_1_comp = h1_36_1 := by
  unfold h1_36_1_comp
  rw [h1_36_fast_eq]
  delta h1_36_1; rfl

theorem h1_36_2_comp_eq : h1_36_2_comp = h1_36_2 := by
  unfold h1_36_2_comp
  rw [h1_36_fast_eq]
  delta h1_36_2; rfl

theorem h1_36_3_comp_eq : h1_36_3_comp = h1_36_3 := by
  unfold h1_36_3_comp
  rw [h1_36_fast_eq]
  delta h1_36_3; rfl

theorem h1_36_4_comp_eq : h1_36_4_comp = h1_36_4 := by
  unfold h1_36_4_comp
  rw [h1_36_fast_eq]
  delta h1_36_4; rfl

theorem h1_36_5_comp_eq : h1_36_5_comp = h1_36_5 := by
  unfold h1_36_5_comp
  rw [h1_36_fast_eq]
  delta h1_36_5; rfl

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5B
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem c2h1_chunk48Trim_eq (cIdx : ℕ) :
    c2h1_chunk48Trim (HatBase.rep2T 24 19 (onesMask 12)) (mkLorMasks 48 24 19 0)
      (onesMask (Nat.mul 12 1048576)) (onesMask (Nat.mul 48 (Nat.mul 110 R)))
      T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 cIdx 7 =
    Nat.land (c2h1_chunk48 cIdx) (onesMask (Nat.mul 48 (Nat.mul 110 R))) := by
  rw [← c2h1_chunk48Fast_eq cIdx]
  unfold c2h1_chunk48Trim c2h1_chunk48Fast; dsimp only
  have hle_L2 : Nat.mul 48 (Nat.mul 110 R) ≤ Nat.mul 48 L2h := by
    change 48 * (110 * R) ≤ 48 * L2h; unfold L2h R; norm_num
  rw [land_onesMask_idem _ _ _ hle_L2]
  let f := c2h1_sub48 (HatBase.rep2T 24 19 (onesMask 12)) (mkLorMasks 48 24 19 0)
    (onesMask (Nat.mul 12 1048576))
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
    (Nat.mul (Nat.mul 2 L2h) cIdx)
  rw [concatTree_eq_lorRange 25165824 f 5 0 7 (by norm_num),
    concatTree_eq_lorRange 25165824 f 5 0 20 (by norm_num),
    show (20 : ℕ) = Nat.add 7 13 from rfl, lorRange_add 25165824 f 7 13 0]
  have hle7 : Nat.mul 48 (Nat.mul 110 R) ≤ Nat.mul 7 25165824 := by
    change 48 * (110 * R) ≤ 7 * 25165824; unfold R; norm_num
  exact (land_lor_shiftLeft_onesMask _ _ _ _ hle7).symm

theorem c2h1_3_comp_eq :
    c2h1_3_comp = Nat.land c2h1_48_3 (onesMask (Nat.mul 48 (Nat.mul 110 R))) := by
  unfold c2h1_3_comp
  exact (c2h1_chunk48Trim_eq 3).trans
    (congrArg (fun x => Nat.land x (onesMask (Nat.mul 48 (Nat.mul 110 R))))
      (show c2h1_chunk48 3 = c2h1_48_3 by delta c2h1_48_3; rfl))

end BandFastA5B
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certAdd2Mask3_of_ok (w rows A B : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hok : (certAdd2Mask3 (mkCertMask w rows) A B).1 = true) :
    certAdd2Mask3 (mkCertMask w rows) A B = certAdd2W w rows A B ∧
    (certAdd2Mask3 (mkCertMask w rows) A B).2 < 2 ^ (mkCertMask w rows).bits := by
  set cm := mkCertMask w rows
  have hA := land_onesMask_lt_a5 A cm.bits
  have hB := land_onesMask_lt_a5 B cm.bits
  have h := certAdd2Clean3_of_ok w rows (Nat.land A cm.maskM) (Nat.land B cm.maskM) hw hrows hA hB hok
  refine ⟨?_, h.2.1⟩
  unfold certAdd2Mask3
  rw [h.1]
  unfold certAdd2W certAddW; dsimp only
  have hm : cm.maskM = onesMask (Nat.mul w (Nat.mul rows R)) := rfl
  rw [hm, land_onesMask_idem A _ _ (le_refl _), land_onesMask_idem B _ _ (le_refl _)]

theorem certAdd2MaskR3_of_ok (w rows A B : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hA : A < 2 ^ (mkCertMask w rows).bits)
    (hok : (certAdd2MaskR3 (mkCertMask w rows) A B).1 = true) :
    certAdd2MaskR3 (mkCertMask w rows) A B = certAdd2W w rows A B ∧
    (certAdd2MaskR3 (mkCertMask w rows) A B).2 < 2 ^ (mkCertMask w rows).bits := by
  have heq : certAdd2MaskR3 (mkCertMask w rows) A B = certAdd2Mask3 (mkCertMask w rows) A B := by
    unfold certAdd2MaskR3 certAdd2Mask3
    have hAm : Nat.land A (mkCertMask w rows).maskM = A :=
      land_onesMask_of_lt A (mkCertMask w rows).bits hA
    rw [hAm]
  rw [heq] at hok ⊢
  exact certAdd2Mask3_of_ok w rows A B hw hrows hok

theorem certAdd2D4_of_ok (w rows A dA B dB : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hA : A < 2 ^ (mkCertMask w rows).bits) (hB : B < 2 ^ (mkCertMask w rows).bits)
    (hdA : dA = dsum0 (2 ^ w) (rows * R) A) (hdB : dB = dsum0 (2 ^ w) (rows * R) B)
    (hok : (certAdd2D4 (mkCertMask w rows) A dA B dB).1 = true) :
    let r := certAdd2D4 (mkCertMask w rows) A dA B dB
    r.1 = (certAdd2W w rows A B).1 ∧ r.2.1 = (certAdd2W w rows A B).2 ∧
    r.2.1 < 2 ^ (mkCertMask w rows).bits ∧ r.2.2 = dsum0 (2 ^ w) (rows * R) r.2.1 := by
  have h := certAdd2Clean3_of_ok w rows A B hw hrows hA hB hok
  unfold certAdd2D4; dsimp only
  refine ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, h.2.1, ?_⟩
  rw [h.2.2, hdA, hdB]; rfl

end BandFastA6
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b4_c24Fast_spec (c1_0 c1_1 : ℕ) :
    let cm := mkCertMask 60 135
    let d0 := mkPairD 60 cm c1_0
    let d1 := mkPairD 60 cm c1_1
    let r := computeBand4_c24Fast cm d0.1 d0.2 d1.1 d1.2
    r.base.ok = true →
      r.base = computeBand4_c24Aux c1_0 c1_1 ∧
      r.c20d.1 = r.base.c2_0 ∧ r.c20d.1 < 2 ^ cm.bits ∧ r.c20d.2 = dsum0 (2 ^ 60) (135 * R) r.c20d.1 ∧
      r.c21d.1 = r.base.c2_1 ∧ r.c21d.1 < 2 ^ cm.bits ∧ r.c21d.2 = dsum0 (2 ^ 60) (135 * R) r.c21d.1 ∧
      r.c40d.1 = r.base.c4_0 ∧ r.c40d.1 < 2 ^ cm.bits ∧ r.c40d.2 = dsum0 (2 ^ 60) (135 * R) r.c40d.1 ∧
      r.c41d.1 = r.base.c4_1 ∧ r.c41d.1 < 2 ^ cm.bits ∧ r.c41d.2 = dsum0 (2 ^ 60) (135 * R) r.c41d.1 := by
  intro cm d0 d1 r hok
  change (computeBand4_c24Fast cm d0.1 d0.2 d1.1 d1.2).base.ok = true at hok
  unfold computeBand4_c24Fast at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨_, _⟩, ha2ok⟩, _⟩, _⟩, ha4ok⟩
  have hd0 := mkPairD_spec 60 135 c1_0 (by norm_num) (by norm_num)
  have hd1 := mkPairD_spec 60 135 c1_1 (by norm_num) (by norm_num)
  have hm0 := certPairFull_spec_60 135 (by norm_num) true c1_0 c1_0 d0.1 d0.2 d0.1 d0.2
    hd0.1 hd0.2.2 hd0.1 hd0.2.2 (fun _ => ⟨rfl, rfl⟩)
  have hm1 := certPairFull_spec_60 135 (by norm_num) false c1_0 c1_1 d0.1 d0.2 d1.1 d1.2
    hd0.1 hd0.2.2 hd1.1 hd1.2.2 (fun h => Bool.noConfusion h)
  have ha2 := certAdd2D4_of_ok 60 135 _ _ _ _ (by norm_num) (by norm_num)
    hm0.2.2.2.2.2.1 hm1.2.2.1 hm0.2.2.2.2.2.2 hm1.2.2.2.1 ha2ok
  have hm2 := certPairFull_spec_60 135 (by norm_num) true _ _ _ _ _ _
    (land_onesMask_of_lt _ cm.bits hm0.2.2.1).symm hm0.2.2.2.1
    (land_onesMask_of_lt _ cm.bits hm0.2.2.1).symm hm0.2.2.2.1 (fun _ => ⟨rfl, rfl⟩)
  have hm3 := certPairFull_spec_60 135 (by norm_num) false _ _ _ _ _ _
    (land_onesMask_of_lt _ cm.bits hm0.2.2.1).symm hm0.2.2.2.1
    (land_onesMask_of_lt _ cm.bits ha2.2.2.1).symm ha2.2.2.2 (fun h => Bool.noConfusion h)
  have ha4 := certAdd2D4_of_ok 60 135 _ _ _ _ (by norm_num) (by norm_num)
    hm2.2.2.2.2.2.1 hm3.2.2.1 hm2.2.2.2.2.2.2 hm3.2.2.2.1 ha4ok
  refine ⟨?_, rfl, hm0.2.2.1, hm0.2.2.2.1, rfl, ha2.2.2.1, ha2.2.2.2,
    rfl, hm2.2.2.1, hm2.2.2.2.1, rfl, ha4.2.2.1, ha4.2.2.2⟩
  change (computeBand4_c24Fast cm d0.1 d0.2 d1.1 d1.2).base = computeBand4_c24Aux c1_0 c1_1
  unfold computeBand4_c24Fast computeBand4_c24Aux; simp only []
  rw [ha4.1, ha4.2.1, hm3.1, hm3.2.1, hm2.1, hm2.2.1, hm2.2.2.2.2.1,
    ha2.1, ha2.2.1, hm1.1, hm1.2.1, hm0.1, hm0.2.1, hm0.2.2.2.2.1]

theorem b4_c678Fast_eq (x : S2B4C24H) (c1_0 c1_1 : ℕ)
    (hc20 : x.c20d.1 = x.base.c2_0 ∧ x.c20d.1 < 2 ^ (mkCertMask 60 135).bits ∧ x.c20d.2 = dsum0 (2 ^ 60) (135 * R) x.c20d.1)
    (hc21 : x.c21d.1 = x.base.c2_1 ∧ x.c21d.1 < 2 ^ (mkCertMask 60 135).bits ∧ x.c21d.2 = dsum0 (2 ^ 60) (135 * R) x.c21d.1)
    (hc40 : x.c40d.1 = x.base.c4_0 ∧ x.c40d.1 < 2 ^ (mkCertMask 60 135).bits ∧ x.c40d.2 = dsum0 (2 ^ 60) (135 * R) x.c40d.1)
    (hc41 : x.c41d.1 = x.base.c4_1 ∧ x.c41d.1 < 2 ^ (mkCertMask 60 135).bits ∧ x.c41d.2 = dsum0 (2 ^ 60) (135 * R) x.c41d.1) :
    let cm135 := mkCertMask 60 135
    let cm5 := mkCertMask 60 5
    let cm10 := mkCertMask 60 10
    let m2w5 := repBin 120 (Nat.mul 5 R) (onesMask 60)
    let m2w10 := repBin 120 (Nat.mul 10 R) (onesMask 60)
    let d0 := mkPairD 60 cm135 c1_0
    let c6 := computeBand4_c6Fast cm135 x
    let y := computeBand4_c78Fast cm135 cm5 cm10 m2w5 m2w10 x.base.c4_0 d0.1 d0.2 c1_0 c1_1 c6
    y.ok = true → y = computeBand4_c678Aux x.base c1_0 c1_1 := by
  intro cm135 cm5 cm10 m2w5 m2w10 d0 c6 y hok
  change (computeBand4_c78Fast cm135 cm5 cm10 m2w5 m2w10 x.base.c4_0 d0.1 d0.2 c1_0 c1_1 (computeBand4_c6Fast cm135 x)).ok = true at hok
  unfold computeBand4_c78Fast computeBand4_c6Fast at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ha6a_ok⟩, ha6_ok⟩, _⟩, _⟩, _⟩, ha7a_ok⟩, ha7_ok⟩, _⟩
  have hd0 := mkPairD_spec 60 135 c1_0 (by norm_num) (by norm_num)
  have hm4 := certPairFull_spec_60 135 (by norm_num) false x.base.c4_0 x.base.c2_0 x.c40d.1 x.c40d.2 x.c20d.1 x.c20d.2
    (hc40.1 ▸ (land_onesMask_of_lt _ cm135.bits hc40.2.1).symm) hc40.2.2
    (hc20.1 ▸ (land_onesMask_of_lt _ cm135.bits hc20.2.1).symm) hc20.2.2 (fun h => Bool.noConfusion h)
  have hm5 := certPairFull_spec_60 135 (by norm_num) false x.base.c4_0 x.base.c2_1 x.c40d.1 x.c40d.2 x.c21d.1 x.c21d.2
    (hc40.1 ▸ (land_onesMask_of_lt _ cm135.bits hc40.2.1).symm) hc40.2.2
    (hc21.1 ▸ (land_onesMask_of_lt _ cm135.bits hc21.2.1).symm) hc21.2.2 (fun h => Bool.noConfusion h)
  have hm6 := certPairFull_spec_60 135 (by norm_num) false x.base.c4_1 x.base.c2_0 x.c41d.1 x.c41d.2 x.c20d.1 x.c20d.2
    (hc41.1 ▸ (land_onesMask_of_lt _ cm135.bits hc41.2.1).symm) hc41.2.2
    (hc20.1 ▸ (land_onesMask_of_lt _ cm135.bits hc20.2.1).symm) hc20.2.2 (fun h => Bool.noConfusion h)
  have ha6a := certAddClean3_of_ok 60 135 _ _ (by norm_num) (by norm_num) hm4.2.2.2.2.2.1 hm5.2.2.1 ha6a_ok
  have ha6 := certAddClean3_of_ok 60 135 _ _ (by norm_num) (by norm_num) ha6a.2.1 hm6.2.2.1 ha6_ok
  have hm7 := certPairFull_spec_60 135 (by norm_num) false _ c1_0 _ _ d0.1 d0.2
    (land_onesMask_of_lt _ cm135.bits hm4.2.2.1).symm hm4.2.2.2.1 hd0.1 hd0.2.2 (fun h => Bool.noConfusion h)
  have hp60 := mkPairD_spec 60 5 (certPairFull 60 cm135 false x.c40d.1 x.c40d.2 x.c20d.1 x.c20d.2).2.1 (by norm_num) (by norm_num)
  have hp11 := mkPairD_spec 60 5 c1_1 (by norm_num) (by norm_num)
  have hp61 := mkPairD_spec 60 5 (certAddClean3 cm135 (certAddClean3 cm135 (certPairFull 60 cm135 false x.c40d.1 x.c40d.2 x.c20d.1 x.c20d.2).2.2.2.1 (certPairFull 60 cm135 false x.c40d.1 x.c40d.2 x.c21d.1 x.c21d.2).2.1).2 (certPairFull 60 cm135 false x.c41d.1 x.c41d.2 x.c20d.1 x.c20d.2).2.1).2 (by norm_num) (by norm_num)
  have hp10 := mkPairD_spec 60 5 c1_0 (by norm_num) (by norm_num)
  have hm8 := certPairLo_spec_60 5 (by norm_num) false _ c1_1 _ _ _ _
    hp60.1 hp60.2.2 hp11.1 hp11.2.2 (fun h => Bool.noConfusion h)
  have hm9 := certPairLo_spec_60 5 (by norm_num) false _ c1_0 _ _ _ _
    hp61.1 hp61.2.2 hp10.1 hp10.2.2 (fun h => Bool.noConfusion h)
  have ha7a := certAddMask3_of_ok 60 5 _ _ (by norm_num) (by norm_num) ha7a_ok
  have ha7 := certAddClean3_of_ok 60 5 _ _ (by norm_num) (by norm_num) ha7a.2 hm9.2.2 ha7_ok
  have hp40 := mkPairD_spec 60 10 x.base.c4_0 (by norm_num) (by norm_num)
  have hm10 := certPairLo_spec_60 10 (by norm_num) true x.base.c4_0 x.base.c4_0 _ _ _ _
    hp40.1 hp40.2.2 hp40.1 hp40.2.2 (fun _ => ⟨rfl, rfl⟩)
  change computeBand4_c78Fast cm135 cm5 cm10 m2w5 m2w10 x.base.c4_0 d0.1 d0.2 c1_0 c1_1 (computeBand4_c6Fast cm135 x) = computeBand4_c678Aux x.base c1_0 c1_1
  unfold computeBand4_c78Fast computeBand4_c6Fast computeBand4_c678Aux; simp only []
  rw [ha7.1, ha7a.1, hm10.1, hm10.2.1, hm9.1, hm9.2.1, hm8.1, hm8.2.1,
    hm7.1, hm7.2.1, hm7.2.2.2.2.1, ha6.1, ha6a.1, hm6.1, hm6.2.1, hm5.1, hm5.2.1, hm4.1, hm4.2.1, hm4.2.2.2.2.1]

theorem b4Fast_aux_eq_of_ok (c1_0 c1_1 : ℕ)
    (hok : (computeBand4Fast_aux c1_0 c1_1).ok4 = true) :
    computeBand4Fast_aux c1_0 c1_1 = computeBand4Aux c1_0 c1_1 := by
  unfold computeBand4Fast_aux at hok ⊢; unfold computeBand4Aux; simp only [] at hok ⊢
  have hok_split : (computeBand4_c24Fast (mkCertMask 60 135) (mkPairD 60 (mkCertMask 60 135) c1_0).1
      (mkPairD 60 (mkCertMask 60 135) c1_0).2 (mkPairD 60 (mkCertMask 60 135) c1_1).1
      (mkPairD 60 (mkCertMask 60 135) c1_1).2).base.ok = true ∧
    (computeBand4_c78Fast (mkCertMask 60 135) (mkCertMask 60 5) (mkCertMask 60 10)
      (repBin 120 (Nat.mul 5 R) (onesMask 60)) (repBin 120 (Nat.mul 10 R) (onesMask 60))
      (computeBand4_c24Fast (mkCertMask 60 135) (mkPairD 60 (mkCertMask 60 135) c1_0).1
        (mkPairD 60 (mkCertMask 60 135) c1_0).2 (mkPairD 60 (mkCertMask 60 135) c1_1).1
        (mkPairD 60 (mkCertMask 60 135) c1_1).2).base.c4_0
      (mkPairD 60 (mkCertMask 60 135) c1_0).1 (mkPairD 60 (mkCertMask 60 135) c1_0).2 c1_0 c1_1
      (computeBand4_c6Fast (mkCertMask 60 135)
        (computeBand4_c24Fast (mkCertMask 60 135) (mkPairD 60 (mkCertMask 60 135) c1_0).1
          (mkPairD 60 (mkCertMask 60 135) c1_0).2 (mkPairD 60 (mkCertMask 60 135) c1_1).1
          (mkPairD 60 (mkCertMask 60 135) c1_1).2))).ok = true := by
    unfold computeBand4_packBaseFast at hok
    simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1.1.1, hok.1.1.1.2⟩
  have hx := b4_c24Fast_spec c1_0 c1_1 hok_split.1
  rcases hx with ⟨hxb, hc20a, hc20b, hc20c, hc21a, hc21b, hc21c, hc40a, hc40b, hc40c, hc41a, hc41b, hc41c⟩
  have hy := b4_c678Fast_eq _ c1_0 c1_1 ⟨hc20a, hc20b, hc20c⟩ ⟨hc21a, hc21b, hc21c⟩
    ⟨hc40a, hc40b, hc40c⟩ ⟨hc41a, hc41b, hc41c⟩ hok_split.2
  rw [b4_packBaseFast_eq, hy, hxb]

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b2_sqrH_spec (inp : S2B2In) (c0 c1 c2 c3 : ℕ)
    (hd0 : inp.d0.1 = Nat.land c0 (mkCertMask 48 316).maskM ∧ inp.d0.2 = dsum0 (2 ^ 48) (316 * R) inp.d0.1)
    (hd1 : inp.d1.1 = Nat.land c1 (mkCertMask 48 316).maskM ∧ inp.d1.2 = dsum0 (2 ^ 48) (316 * R) inp.d1.1)
    (hd2 : inp.d2.1 = Nat.land c2 (mkCertMask 48 316).maskM ∧ inp.d2.2 = dsum0 (2 ^ 48) (316 * R) inp.d2.1)
    (hd0s : inp.d0_s.1 = Nat.land c0 (mkCertMask 48 110).maskM ∧ inp.d0_s.2 = dsum0 (2 ^ 48) (110 * R) inp.d0_s.1)
    (hd1s : inp.d1_s.1 = Nat.land c1 (mkCertMask 48 110).maskM ∧ inp.d1_s.2 = dsum0 (2 ^ 48) (110 * R) inp.d1_s.1)
    (hd2s : inp.d2_s.1 = Nat.land c2 (mkCertMask 48 110).maskM ∧ inp.d2_s.2 = dsum0 (2 ^ 48) (110 * R) inp.d2_s.1)
    (hd3s : inp.d3_s.1 = Nat.land c3 (mkCertMask 48 110).maskM ∧ inp.d3_s.2 = dsum0 (2 ^ 48) (110 * R) inp.d3_s.1) :
    let cm316 := mkCertMask 48 316
    let cm110 := mkCertMask 48 110
    let m2w110 := repBin 96 (Nat.mul 110 R) (onesMask 48)
    let r := computeBand2_sqrH cm316 cm110 m2w110 inp
    r.base.ok = true →
      r.base = computeBand2_sqrAux c0 c1 c2 c3 ∧
      r.d0.1 = r.base.c0 ∧ r.d0.1 < 2 ^ cm316.bits ∧ r.d0.2 = dsum0 (2 ^ 48) (316 * R) r.d0.1 ∧
      r.d1.1 = r.base.c1 ∧ r.d1.1 < 2 ^ cm316.bits ∧ r.d1.2 = dsum0 (2 ^ 48) (316 * R) r.d1.1 ∧
      r.d2.1 = r.base.c2 ∧ r.d2.1 < 2 ^ cm316.bits ∧ r.d2.2 = dsum0 (2 ^ 48) (316 * R) r.d2.1 := by
  intro cm316 cm110 m2w110 r hok
  simp only [r] at hok; unfold computeBand2_sqrH at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, ha1ok⟩, ha2aok⟩, ha2ok⟩, ha3aok⟩, ha3bok⟩, ha3ok⟩
  have hm0 := certPairFull_spec_48 316 (by decide) true c0 c0 _ _ _ _ hd0.1 hd0.2 hd0.1 hd0.2 (by simp)
  have hm1 := certPairFull_spec_48 316 (by decide) false c0 c1 _ _ _ _ hd0.1 hd0.2 hd1.1 hd1.2 (by simp)
  have hm2 := certPairFull_spec_48 316 (by decide) false c0 c2 _ _ _ _ hd0.1 hd0.2 hd2.1 hd2.2 (by simp)
  have hm3 := certPairLo_spec_48 110 (by decide) false c0 c3 _ _ _ _ hd0s.1 hd0s.2 hd3s.1 hd3s.2 (by simp)
  have hm4 := certPairFull_spec_48 316 (by decide) true c1 c1 _ _ _ _ hd1.1 hd1.2 hd1.1 hd1.2 (by simp)
  have hm5 := certPairLo_spec_48 110 (by decide) false c1 c2 _ _ _ _ hd1s.1 hd1s.2 hd2s.1 hd2s.2 (by simp)
  have ha1 := certAdd2D4_of_ok 48 316 _ _ _ _ (by decide) (by decide)
    hm0.2.2.2.2.2.1 hm1.2.2.1 hm0.2.2.2.2.2.2 hm1.2.2.2.1 ha1ok
  have ha2a := certAdd2D4_of_ok 48 316 _ _ _ _ (by decide) (by decide)
    hm4.2.2.1 hm1.2.2.2.2.2.1 hm4.2.2.2.1 hm1.2.2.2.2.2.2 ha2aok
  have ha2 := certAdd2D4_of_ok 48 316 _ _ _ _ (by decide) (by decide)
    ha2a.2.2.1 hm2.2.2.1 ha2a.2.2.2 hm2.2.2.2.1 ha2ok
  have ha3a := certAdd2Mask3_of_ok 48 110 _ _ (by decide) (by decide) ha3aok
  have ha3b := certAdd2Clean3_of_ok 48 110 _ _ (by decide) (by decide) ha3a.2 hm3.2.2 ha3bok
  have ha3 := certAdd2Clean3_of_ok 48 110 _ _ (by decide) (by decide) ha3b.2.1 hm5.2.2 ha3ok
  refine ⟨?_, rfl, hm0.2.2.1, hm0.2.2.2.1, rfl, ha1.2.2.1, ha1.2.2.2, rfl, ha2.2.2.1, ha2.2.2.2⟩
  simp only [r]; unfold computeBand2_sqrH computeBand2_sqrAux; simp only []
  rw [ha3.1, ha3b.1, ha3a.1, ha2.1, ha2.2.1, ha2a.1, ha2a.2.1, ha1.1, ha1.2.1,
    hm5.1, hm5.2.1, hm4.1, hm4.2.1, hm4.2.2.2.2.1, hm3.1, hm3.2.1,
    hm2.1, hm2.2.1, hm2.2.2.2.2.1, hm1.1, hm1.2.1, hm1.2.2.2.2.1, hm0.1, hm0.2.1, hm0.2.2.2.2.1]
theorem b2_k5Fast_eq (c0 c1 c2 : ℕ) (k4 : S2B2C4)
    (hk40 : ℕ × ℕ) (hk41 : ℕ × ℕ) (hc10 : ℕ × ℕ) (hc11 : ℕ × ℕ)
    (h0 : hk40.1 = Nat.land k4.c0 (mkCertMask 48 316).maskM ∧ hk40.2 = dsum0 (2 ^ 48) (316 * R) hk40.1)
    (h1 : hk41.1 = Nat.land k4.c1 (mkCertMask 48 316).maskM ∧ hk41.2 = dsum0 (2 ^ 48) (316 * R) hk41.1)
    (h2 : hc10.1 = Nat.land c0 (mkCertMask 48 316).maskM ∧ hc10.2 = dsum0 (2 ^ 48) (316 * R) hc10.1)
    (h3 : hc11.1 = Nat.land c1 (mkCertMask 48 316).maskM ∧ hc11.2 = dsum0 (2 ^ 48) (316 * R) hc11.1) :
    let cm316 := mkCertMask 48 316
    let cm166 := mkCertMask 48 166
    let m2w166 := repBin 96 (Nat.mul 166 R) (onesMask 48)
    let r := computeBand2_k5Fast cm316 cm166 m2w166 hk40 hk41 hc10 hc11
      (mkPairD 48 cm166 k4.c0) (mkPairD 48 cm166 k4.c1) (mkPairD 48 cm166 k4.c2)
      (mkPairD 48 cm166 c0) (mkPairD 48 cm166 c1) (mkPairD 48 cm166 c2)
    r.ok = true → r = computeBand2_k5Aux c0 c1 c2 k4 := by
  intro cm316 cm166 m2w166 r hok
  simp only [r] at hok; unfold computeBand2_k5Fast at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ha51ok⟩, ha52aok⟩, ha52bok⟩, ha52cok⟩, ha52ok⟩
  have hm12 := certPairFull_spec_48 316 (by decide) false k4.c0 c1 _ _ _ _ h0.1 h0.2 h3.1 h3.2 (by simp)
  have hm13 := certPairFull_spec_48 316 (by decide) false k4.c1 c0 _ _ _ _ h1.1 h1.2 h2.1 h2.2 (by simp)
  have hp40 := mkPairD_spec 48 166 k4.c0 (by decide) (by decide)
  have hp41 := mkPairD_spec 48 166 k4.c1 (by decide) (by decide)
  have hp42 := mkPairD_spec 48 166 k4.c2 (by decide) (by decide)
  have hp10 := mkPairD_spec 48 166 c0 (by decide) (by decide)
  have hp11 := mkPairD_spec 48 166 c1 (by decide) (by decide)
  have hp12 := mkPairD_spec 48 166 c2 (by decide) (by decide)
  have hm14 := certPairLo_spec_48 166 (by decide) false k4.c0 c2 _ _ _ _ hp40.1 hp40.2.2 hp12.1 hp12.2.2 (by simp)
  have hm15 := certPairLo_spec_48 166 (by decide) false k4.c1 c1 _ _ _ _ hp41.1 hp41.2.2 hp11.1 hp11.2.2 (by simp)
  have hm16 := certPairLo_spec_48 166 (by decide) false k4.c2 c0 _ _ _ _ hp42.1 hp42.2.2 hp10.1 hp10.2.2 (by simp)
  have ha51 := certAddClean3_of_ok 48 316 _ _ (by decide) (by decide) hm12.2.2.1 hm13.2.2.1 ha51ok
  have ha52a := certAddMask3_of_ok 48 166 _ _ (by decide) (by decide) ha52aok
  have ha52b := certAddClean3_of_ok 48 166 _ _ (by decide) (by decide) ha52a.2 hm14.2.2 ha52bok
  have ha52c := certAddClean3_of_ok 48 166 _ _ (by decide) (by decide) ha52b.2.1 hm15.2.2 ha52cok
  have ha52 := certAddClean3_of_ok 48 166 _ _ (by decide) (by decide) ha52c.2.1 hm16.2.2 ha52ok
  simp only [r]; unfold computeBand2_k5Fast computeBand2_k5Aux; simp only []
  rw [ha52.1, ha52c.1, ha52b.1, ha52a.1, ha51.1, hm16.1, hm16.2.1, hm15.1, hm15.2.1,
    hm14.1, hm14.2.1, hm13.1, hm13.2.1, hm13.2.2.2.2.1, hm12.1, hm12.2.1, hm12.2.2.2.2.1]
theorem b2Fast_aux_eq_of_ok (c0 c1 c2 c3 : ℕ)
    (hok : (computeBand2Fast_aux c0 c1 c2 c3).ok2 = true) :
    computeBand2Fast_aux c0 c1 c2 c3 = computeBand2Aux c0 c1 c2 c3 := by
  unfold computeBand2Fast_aux computeBand2_finFast computeBand2_b4Fast computeBand2_b5Fast at hok ⊢
  unfold computeBand2Aux computeBand2_b4 computeBand2_b5Aux; simp only [] at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have h10 := mkPairD_spec 48 316 c0 (by decide) (by decide)
  have h11 := mkPairD_spec 48 316 c1 (by decide) (by decide)
  have h12 := mkPairD_spec 48 316 c2 (by decide) (by decide)
  have hs0 := mkPairD_spec 48 110 c0 (by decide) (by decide)
  have hs1 := mkPairD_spec 48 110 c1 (by decide) (by decide)
  have hs2 := mkPairD_spec 48 110 c2 (by decide) (by decide)
  have hs3 := mkPairD_spec 48 110 c3 (by decide) (by decide)
  set k2 := computeBand2_sqrH (mkCertMask 48 316) (mkCertMask 48 110)
    (repBin 96 (Nat.mul 110 R) (onesMask 48)) (mkB2In (mkCertMask 48 316) (mkCertMask 48 110) c0 c1 c2 c3)
  have hk2 := b2_sqrH_spec (mkB2In (mkCertMask 48 316) (mkCertMask 48 110) c0 c1 c2 c3) c0 c1 c2 c3
    ⟨h10.1, h10.2.2⟩ ⟨h11.1, h11.2.2⟩ ⟨h12.1, h12.2.2⟩
    ⟨hs0.1, hs0.2.2⟩ ⟨hs1.1, hs1.2.2⟩ ⟨hs2.1, hs2.2.2⟩ ⟨hs3.1, hs3.2.2⟩ hok.1.1.1.1
  rcases hk2 with ⟨hk2b, hk2d0a, hk2d0b, hk2d0c, hk2d1a, hk2d1b, hk2d1c, hk2d2a, hk2d2b, hk2d2c⟩
  have hks0 := mkPairD_spec 48 110 k2.base.c0 (by decide) (by decide)
  have hks1 := mkPairD_spec 48 110 k2.base.c1 (by decide) (by decide)
  have hks2 := mkPairD_spec 48 110 k2.base.c2 (by decide) (by decide)
  have hks3 := mkPairD_spec 48 110 k2.base.c3 (by decide) (by decide)
  have hk4 := b2_sqrH_spec (mkB2InFromD (mkCertMask 48 110) k2) k2.base.c0 k2.base.c1 k2.base.c2 k2.base.c3
    ⟨hk2d0a ▸ (land_onesMask_of_lt _ _ hk2d0b).symm, hk2d0c⟩
    ⟨hk2d1a ▸ (land_onesMask_of_lt _ _ hk2d1b).symm, hk2d1c⟩
    ⟨hk2d2a ▸ (land_onesMask_of_lt _ _ hk2d2b).symm, hk2d2c⟩
    ⟨hks0.1, hks0.2.2⟩ ⟨hks1.1, hks1.2.2⟩ ⟨hks2.1, hks2.2.2⟩ ⟨hks3.1, hks3.2.2⟩ hok.1.1.1.2
  rcases hk4 with ⟨hk4b, hk4d0a, hk4d0b, hk4d0c, hk4d1a, hk4d1b, hk4d1c, _, _, _⟩
  have hk5 := b2_k5Fast_eq c0 c1 c2 _ _ _ _ _
    ⟨hk4d0a ▸ (land_onesMask_of_lt _ _ hk4d0b).symm, hk4d0c⟩
    ⟨hk4d1a ▸ (land_onesMask_of_lt _ _ hk4d1b).symm, hk4d1c⟩
    ⟨h10.1, h10.2.2⟩ ⟨h11.1, h11.2.2⟩ hok.1.1.2
  simp only [pqWordWH_48_316, baseRamp48_land49_eq,
    packWin16Tree_eq 48 36 8 true winLen2 _ (by decide),
    packWin16Tree_eq 48 36 12 false winLen2 _ (by decide)]
  dsimp only [k2, mkB2In] at *; rw [hk5, hk4b, hk2b]
end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1_m2AFast_spec (h0 h1 h2 h3 h4 h5 : ℕ) :
    let cm := mkCertMask 36 400
    let a := computeBand1_m2AFast cm (mkB1H1_400 cm h0 h1 h2 h3 h4 h5)
    let r := computeBand1_m2AAux h0 h1 h2 h3 h4 h5
    a.ok = r.ok ∧
    PairD400Spec a.m00 r.m00 ∧ PairD400Spec a.m01 r.m01 ∧ PairD400Spec a.m02 r.m02 ∧
    PairD400Spec a.m03 r.m03 ∧ PairD400Spec a.m04 r.m04 ∧ PairD400Spec a.m05 r.m05 ∧
    PairD400Spec a.m11 r.m11 ∧ PairD400Spec a.m12 r.m12 := by
  intro cm a r
  have s0 := mkPairD_spec 36 400 h0 (by norm_num) (by norm_num)
  have s1 := mkPairD_spec 36 400 h1 (by norm_num) (by norm_num)
  have s2 := mkPairD_spec 36 400 h2 (by norm_num) (by norm_num)
  have s3 := mkPairD_spec 36 400 h3 (by norm_num) (by norm_num)
  have s4 := mkPairD_spec 36 400 h4 (by norm_num) (by norm_num)
  have s5 := mkPairD_spec 36 400 h5 (by norm_num) (by norm_num)
  have p00 := certPairFull_spec_36 400 (by norm_num) true h0 h0 _ _ _ _ s0.1 s0.2.2 s0.1 s0.2.2 (fun _ => ⟨rfl, rfl⟩)
  have p01 := certPairFull_spec_36 400 (by norm_num) false h0 h1 _ _ _ _ s0.1 s0.2.2 s1.1 s1.2.2 (fun h => Bool.noConfusion h)
  have p02 := certPairFull_spec_36 400 (by norm_num) false h0 h2 _ _ _ _ s0.1 s0.2.2 s2.1 s2.2.2 (fun h => Bool.noConfusion h)
  have p03 := certPairFull_spec_36 400 (by norm_num) false h0 h3 _ _ _ _ s0.1 s0.2.2 s3.1 s3.2.2 (fun h => Bool.noConfusion h)
  have p04 := certPairFull_spec_36 400 (by norm_num) false h0 h4 _ _ _ _ s0.1 s0.2.2 s4.1 s4.2.2 (fun h => Bool.noConfusion h)
  have p05 := certPairFull_spec_36 400 (by norm_num) false h0 h5 _ _ _ _ s0.1 s0.2.2 s5.1 s5.2.2 (fun h => Bool.noConfusion h)
  have p11 := certPairFull_spec_36 400 (by norm_num) true h1 h1 _ _ _ _ s1.1 s1.2.2 s1.1 s1.2.2 (fun _ => ⟨rfl, rfl⟩)
  have p12 := certPairFull_spec_36 400 (by norm_num) false h1 h2 _ _ _ _ s1.1 s1.2.2 s2.1 s2.2.2 (fun h => Bool.noConfusion h)
  unfold PairD400Spec
  change (computeBand1_m2AFast cm (mkB1H1_400 cm h0 h1 h2 h3 h4 h5)).ok = (computeBand1_m2AAux h0 h1 h2 h3 h4 h5).ok ∧ _
  unfold computeBand1_m2AFast computeBand1_m2AAux mkB1H1_400; extract_lets
  exact ⟨by rw [p00.1, p01.1, p02.1, p03.1, p04.1, p05.1, p11.1, p12.1],
    p00.2, p01.2, p02.2, p03.2, p04.2, p05.2, p11.2, p12.2⟩

theorem b1_m2BFast_spec (h0 h1 h2 h3 h4 h5 : ℕ) :
    let cm400 := mkCertMask 36 400
    let cm353 := mkCertMask 36 353
    let cm234 := mkCertMask 36 234
    let b := computeBand1_m2BFast cm400 cm353 (mkB1H1_400 cm400 h0 h1 h2 h3 h4 h5)
      (mkB1H1_rem cm353 cm234 h0 h1 h2 h3 h4 h5)
    let r := computeBand1_m2BAux h1 h2 h3 h4 h5
    b.ok = r.ok ∧
    PairD400Spec b.m13 r.m13 ∧ PairD400Spec b.m14 r.m14 ∧ PairD400Spec b.m15 r.m15 ∧
    PairD400Spec b.m22 r.m22 ∧ PairD400Spec b.m23 r.m23 ∧ PairD400Spec b.m24 r.m24 ∧
    (b.m25.1 = r.m25.1 ∧ b.m25.1 < 2 ^ cm353.bits) ∧
    PairD400Spec b.m33 r.m33 ∧ (b.m34.1 = r.m34.1 ∧ b.m34.1 < 2 ^ cm353.bits) := by
  intro cm400 cm353 cm234 b r
  have s1 := mkPairD_spec 36 400 h1 (by norm_num) (by norm_num)
  have s2 := mkPairD_spec 36 400 h2 (by norm_num) (by norm_num)
  have s3 := mkPairD_spec 36 400 h3 (by norm_num) (by norm_num)
  have s4 := mkPairD_spec 36 400 h4 (by norm_num) (by norm_num)
  have s5 := mkPairD_spec 36 400 h5 (by norm_num) (by norm_num)
  have t2 := mkPairD_spec 36 353 h2 (by norm_num) (by norm_num)
  have t3 := mkPairD_spec 36 353 h3 (by norm_num) (by norm_num)
  have t4 := mkPairD_spec 36 353 h4 (by norm_num) (by norm_num)
  have t5 := mkPairD_spec 36 353 h5 (by norm_num) (by norm_num)
  have p13 := certPairFull_spec_36 400 (by norm_num) false h1 h3 _ _ _ _ s1.1 s1.2.2 s3.1 s3.2.2 (fun h => Bool.noConfusion h)
  have p14 := certPairFull_spec_36 400 (by norm_num) false h1 h4 _ _ _ _ s1.1 s1.2.2 s4.1 s4.2.2 (fun h => Bool.noConfusion h)
  have p15 := certPairFull_spec_36 400 (by norm_num) false h1 h5 _ _ _ _ s1.1 s1.2.2 s5.1 s5.2.2 (fun h => Bool.noConfusion h)
  have p22 := certPairFull_spec_36 400 (by norm_num) true h2 h2 _ _ _ _ s2.1 s2.2.2 s2.1 s2.2.2 (fun _ => ⟨rfl, rfl⟩)
  have p23 := certPairFull_spec_36 400 (by norm_num) false h2 h3 _ _ _ _ s2.1 s2.2.2 s3.1 s3.2.2 (fun h => Bool.noConfusion h)
  have p24 := certPairFull_spec_36 400 (by norm_num) false h2 h4 _ _ _ _ s2.1 s2.2.2 s4.1 s4.2.2 (fun h => Bool.noConfusion h)
  have p25 := certPairFull_spec_36 353 (by norm_num) false h2 h5 _ _ _ _ t2.1 t2.2.2 t5.1 t5.2.2 (fun h => Bool.noConfusion h)
  have p33 := certPairFull_spec_36 400 (by norm_num) true h3 h3 _ _ _ _ s3.1 s3.2.2 s3.1 s3.2.2 (fun _ => ⟨rfl, rfl⟩)
  have p34 := certPairFull_spec_36 353 (by norm_num) false h3 h4 _ _ _ _ t3.1 t3.2.2 t4.1 t4.2.2 (fun h => Bool.noConfusion h)
  unfold PairD400Spec
  change (computeBand1_m2BFast cm400 cm353 (mkB1H1_400 cm400 h0 h1 h2 h3 h4 h5) (mkB1H1_rem cm353 cm234 h0 h1 h2 h3 h4 h5)).ok = (computeBand1_m2BAux h1 h2 h3 h4 h5).ok ∧ _
  unfold computeBand1_m2BFast computeBand1_m2BAux mkB1H1_400 mkB1H1_rem; extract_lets
  exact ⟨by rw [p13.1, p14.1, p15.1, p22.1, p23.1, p24.1, p25.1, p33.1, p34.1],
    p13.2, p14.2, p15.2, p22.2, p23.2, p24.2, ⟨p25.2.1, p25.2.2.1⟩, p33.2, ⟨p34.2.1, p34.2.2.1⟩⟩

theorem b1_k2Fast_spec (h0 h1 h2 h3 h4 h5 : ℕ) :
    let cm400 := mkCertMask 36 400
    let cm353 := mkCertMask 36 353
    let cm234 := mkCertMask 36 234
    let r := computeBand1_k2Fast cm400 cm353 (mkB1H1_400 cm400 h0 h1 h2 h3 h4 h5)
      (mkB1H1_rem cm353 cm234 h0 h1 h2 h3 h4 h5)
    r.base.ok = true →
      r.base = computeBand1_k2Aux h0 h1 h2 h3 h4 h5 ∧
      r.k0.1 = r.base.h0 ∧ r.k0.1 < 2 ^ cm400.bits ∧ r.k0.2 = dsum0 (2 ^ 36) (400 * R) r.k0.1 ∧
      r.k1.1 = r.base.h1 ∧ r.k1.1 < 2 ^ cm400.bits ∧ r.k1.2 = dsum0 (2 ^ 36) (400 * R) r.k1.1 ∧
      r.k2.1 = r.base.h2 ∧ r.k2.1 < 2 ^ cm400.bits ∧ r.k2.2 = dsum0 (2 ^ 36) (400 * R) r.k2.1 ∧
      r.k3.1 = r.base.h3 ∧ r.k3.1 < 2 ^ cm400.bits ∧ r.k3.2 = dsum0 (2 ^ 36) (400 * R) r.k3.1 ∧
      r.k4.1 = r.base.h4 ∧ r.k4.1 < 2 ^ cm400.bits ∧ r.k4.2 = dsum0 (2 ^ 36) (400 * R) r.k4.1 ∧
      r.k5.1 = r.base.h5 ∧ r.k5.1 < 2 ^ cm400.bits ∧ r.k5.2 = dsum0 (2 ^ 36) (400 * R) r.k5.1 := by
  intro cm400 cm353 cm234 r hok
  have ha := b1_m2AFast_spec h0 h1 h2 h3 h4 h5
  have hb := b1_m2BFast_spec h0 h1 h2 h3 h4 h5
  rcases ha with ⟨haok, s00, s01, s02, s03, s04, s05, s11, s12⟩
  rcases hb with ⟨hbok, s13, s14, s15, s22, s23, s24, s25, s33, s34⟩
  change (computeBand1_k2Fast cm400 cm353 (mkB1H1_400 cm400 h0 h1 h2 h3 h4 h5) (mkB1H1_rem cm353 cm234 h0 h1 h2 h3 h4 h5)).base.ok = true at hok
  unfold computeBand1_k2Fast computeBand1_h2LoFast computeBand1_h2HiFast computeBand1_h2Hi56Fast at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨_, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2a⟩, l2⟩, l3a⟩, l3b⟩, l3⟩, l4a⟩, l4b⟩, l4c⟩, l4⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5a, h5b⟩, h5c⟩, h5d⟩, h5⟩, h6a⟩, h6b⟩, h6c⟩, h6d⟩, h6⟩, h7a⟩, h7b⟩, h7c⟩, h7⟩⟩
  have q1 := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) s00.2.2.2.2.1 s01.2.1 s00.2.2.2.2.2 s01.2.2.1 l1
  have q2a := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) s11.2.1 s01.2.2.2.2.1 s11.2.2.1 s01.2.2.2.2.2 l2a
  have q2 := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q2a.2.2.1 s02.2.1 q2a.2.2.2 s02.2.2.1 l2
  have q3a := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) s11.2.2.2.2.1 s02.2.2.2.2.1 s11.2.2.2.2.2 s02.2.2.2.2.2 l3a
  have q3b := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q3a.2.2.1 s03.2.1 q3a.2.2.2 s03.2.2.1 l3b
  have q3 := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q3b.2.2.1 s12.2.1 q3b.2.2.2 s12.2.2.1 l3
  have q4a := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) s22.2.1 s03.2.2.2.2.1 s22.2.2.1 s03.2.2.2.2.2 l4a
  have q4b := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q4a.2.2.1 s12.2.2.2.2.1 q4a.2.2.2 s12.2.2.2.2.2 l4b
  have q4c := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q4b.2.2.1 s04.2.1 q4b.2.2.2 s04.2.2.1 l4c
  have q4 := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q4c.2.2.1 s13.2.1 q4c.2.2.2 s13.2.2.1 l4
  have q5a := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) s22.2.2.2.2.1 s04.2.2.2.2.1 s22.2.2.2.2.2 s04.2.2.2.2.2 h5a
  have q5b := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q5a.2.2.1 s13.2.2.2.2.1 q5a.2.2.2 s13.2.2.2.2.2 h5b
  have q5c := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q5b.2.2.1 s05.2.1 q5b.2.2.2 s05.2.2.1 h5c
  have q5d := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q5c.2.2.1 s14.2.1 q5c.2.2.2 s14.2.2.1 h5d
  have q5 := certAdd2D4_of_ok 36 400 _ _ _ _ (by norm_num) (by norm_num) q5d.2.2.1 s23.2.1 q5d.2.2.2 s23.2.2.1 h5
  have q6a := certAdd2Clean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) s33.2.1 s05.2.2.2.2.1 h6a
  have q6b := certAdd2Clean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q6a.2.1 s14.2.2.2.2.1 h6b
  have q6c := certAdd2Clean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q6b.2.1 s23.2.2.2.2.1 h6c
  have q6d := certAdd2Clean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q6c.2.1 s15.2.1 h6d
  have q6 := certAdd2Clean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q6d.2.1 s24.2.1 h6
  have q7a := certAdd2Mask3_of_ok 36 353 _ _ (by norm_num) (by norm_num) h7a
  have q7b := certAdd2MaskR3_of_ok 36 353 _ _ (by norm_num) (by norm_num) q7a.2 h7b
  have q7c := certAdd2Clean3_of_ok 36 353 _ _ (by norm_num) (by norm_num) q7b.2 s25.2 h7c
  have q7 := certAdd2Clean3_of_ok 36 353 _ _ (by norm_num) (by norm_num) q7c.2.1 s34.2 h7
  refine ⟨?_, rfl, s00.2.1, s00.2.2.1, rfl, q1.2.2.1, q1.2.2.2, rfl, q2.2.2.1, q2.2.2.2,
    rfl, q3.2.2.1, q3.2.2.2, rfl, q4.2.2.1, q4.2.2.2, rfl, q5.2.2.1, q5.2.2.2⟩
  simp only [r]; unfold computeBand1_k2Fast computeBand1_h2LoFast computeBand1_h2HiFast computeBand1_h2Hi56Fast computeBand1_k2Aux computeBand1_h2Lo computeBand1_h2Hi; simp only []
  rw [haok, hbok,
    q7.1, q7c.1, q7b.1, q7a.1, q6.1, q6d.1, q6c.1, q6b.1, q6a.1,
    q5.1, q5.2.1, q5d.1, q5d.2.1, q5c.1, q5c.2.1, q5b.1, q5b.2.1, q5a.1, q5a.2.1,
    q4.1, q4.2.1, q4c.1, q4c.2.1, q4b.1, q4b.2.1, q4a.1, q4a.2.1,
    q3.1, q3.2.1, q3b.1, q3b.2.1, q3a.1, q3a.2.1,
    q2.1, q2.2.1, q2a.1, q2a.2.1, q1.1, q1.2.1,
    s00.1, s00.2.2.2.1, s01.1, s01.2.2.2.1, s02.1, s02.2.2.2.1, s03.1, s03.2.2.2.1,
    s04.1, s04.2.2.2.1, s05.1, s05.2.2.2.1, s11.1, s11.2.2.2.1, s12.1, s12.2.2.2.1,
    s13.1, s13.2.2.2.1, s14.1, s14.2.2.2.1, s15.1, s15.2.2.2.1, s22.1, s22.2.2.2.1,
    s23.1, s23.2.2.2.1, s24.1, s24.2.2.2.1, s25.1, s33.1, s33.2.2.2.1, s34.1]

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1_m3AFast_spec (h2o : S2B1H2DOut) (h0 h1 h2_1 h3 h4 h5 : ℕ)
    (hk0 : h2o.k0.1 = h2o.base.h0 ∧ h2o.k0.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k0.2 = dsum0 (2 ^ 36) (400 * R) h2o.k0.1)
    (hk1 : h2o.k1.1 = h2o.base.h1 ∧ h2o.k1.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k1.2 = dsum0 (2 ^ 36) (400 * R) h2o.k1.1)
    (hk2 : h2o.k2.1 = h2o.base.h2 ∧ h2o.k2.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k2.2 = dsum0 (2 ^ 36) (400 * R) h2o.k2.1)
    (hk3 : h2o.k3.1 = h2o.base.h3 ∧ h2o.k3.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k3.2 = dsum0 (2 ^ 36) (400 * R) h2o.k3.1)
    (hk4 : h2o.k4.1 = h2o.base.h4 ∧ h2o.k4.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k4.2 = dsum0 (2 ^ 36) (400 * R) h2o.k4.1) :
    let cm400 := mkCertMask 36 400
    let cm234 := mkCertMask 36 234
    let a := computeBand1_m3AFast cm400 (mkB1H2DFrom cm234 h2o) (mkB1H1_400 cm400 h0 h1 h2_1 h3 h4 h5)
    a = computeBand1_m3AAux h2o.base h0 h1 h2_1 h3 h4 h5 ∧
    a.k04.1 < 2 ^ cm400.bits ∧ a.k13.1 < 2 ^ cm400.bits ∧ a.k22.1 < 2 ^ cm400.bits ∧
    a.k31.1 < 2 ^ cm400.bits ∧ a.k40.1 < 2 ^ cm400.bits ∧ a.k05.1 < 2 ^ cm400.bits ∧
    a.k14.1 < 2 ^ cm400.bits ∧ a.k23.1 < 2 ^ cm400.bits ∧
    a.k04.2 < 2 ^ cm400.bits ∧ a.k13.2 < 2 ^ cm400.bits ∧ a.k22.2 < 2 ^ cm400.bits ∧
    a.k31.2 < 2 ^ cm400.bits ∧ a.k40.2 < 2 ^ cm400.bits := by
  intro cm400 cm234 a
  have s0 := mkPairD_spec 36 400 h0 (by norm_num) (by norm_num)
  have s1 := mkPairD_spec 36 400 h1 (by norm_num) (by norm_num)
  have s2 := mkPairD_spec 36 400 h2_1 (by norm_num) (by norm_num)
  have s3 := mkPairD_spec 36 400 h3 (by norm_num) (by norm_num)
  have s4 := mkPairD_spec 36 400 h4 (by norm_num) (by norm_num)
  have s5 := mkPairD_spec 36 400 h5 (by norm_num) (by norm_num)
  have p04 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h0 h4 _ _ _ _ (hk0.1 ▸ (land_onesMask_of_lt _ cm400.bits hk0.2.1).symm) hk0.2.2 s4.1 s4.2.2 (fun h => Bool.noConfusion h)
  have p13 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h1 h3 _ _ _ _ (hk1.1 ▸ (land_onesMask_of_lt _ cm400.bits hk1.2.1).symm) hk1.2.2 s3.1 s3.2.2 (fun h => Bool.noConfusion h)
  have p22 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h2 h2_1 _ _ _ _ (hk2.1 ▸ (land_onesMask_of_lt _ cm400.bits hk2.2.1).symm) hk2.2.2 s2.1 s2.2.2 (fun h => Bool.noConfusion h)
  have p31 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h3 h1 _ _ _ _ (hk3.1 ▸ (land_onesMask_of_lt _ cm400.bits hk3.2.1).symm) hk3.2.2 s1.1 s1.2.2 (fun h => Bool.noConfusion h)
  have p40 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h4 h0 _ _ _ _ (hk4.1 ▸ (land_onesMask_of_lt _ cm400.bits hk4.2.1).symm) hk4.2.2 s0.1 s0.2.2 (fun h => Bool.noConfusion h)
  have p05 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h0 h5 _ _ _ _ (hk0.1 ▸ (land_onesMask_of_lt _ cm400.bits hk0.2.1).symm) hk0.2.2 s5.1 s5.2.2 (fun h => Bool.noConfusion h)
  have p14 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h1 h4 _ _ _ _ (hk1.1 ▸ (land_onesMask_of_lt _ cm400.bits hk1.2.1).symm) hk1.2.2 s4.1 s4.2.2 (fun h => Bool.noConfusion h)
  have p23 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h2 h3 _ _ _ _ (hk2.1 ▸ (land_onesMask_of_lt _ cm400.bits hk2.2.1).symm) hk2.2.2 s3.1 s3.2.2 (fun h => Bool.noConfusion h)
  change computeBand1_m3AFast (mkCertMask 36 400) (mkB1H2DFrom (mkCertMask 36 234) h2o) (mkB1H1_400 (mkCertMask 36 400) h0 h1 h2_1 h3 h4 h5) = computeBand1_m3AAux h2o.base h0 h1 h2_1 h3 h4 h5 ∧ _
  unfold computeBand1_m3AFast computeBand1_m3AAux mkB1H2DFrom mkB1H1_400; extract_lets
  refine ⟨?_, p04.2.2.1, p13.2.2.1, p22.2.2.1, p31.2.2.1, p40.2.2.1, p05.2.2.1, p14.2.2.1, p23.2.2.1,
    p04.2.2.2.2.2.1, p13.2.2.2.2.2.1, p22.2.2.2.2.2.1, p31.2.2.2.2.2.1, p40.2.2.2.2.2.1⟩
  rw [p04.1, p13.1, p22.1, p31.1, p40.1, p05.1, p14.1, p23.1,
    p04.2.1, p04.2.2.2.2.1, p13.2.1, p13.2.2.2.2.1, p22.2.1, p22.2.2.2.2.1, p31.2.1, p31.2.2.2.2.1,
    p40.2.1, p40.2.2.2.2.1, p05.2.1, p05.2.2.2.2.1, p14.2.1, p14.2.2.2.2.1, p23.2.1, p23.2.2.2.2.1]

end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem c4h1_0_pack_eq : c4h1_0_pack.val = c4h1_60_0 :=
  (c4h1_0_pack.property.trans (gatedVal_eq True.intro c4h1_0_comp)).trans c4h1_0_comp_eq

def c4h1_0_bar : PLift (c4h1_0_pack.val = c4h1_60_0 ∧ Nat.beq (Nat.land c4h1_0_pack.val 0) 0 = true) :=
  ⟨⟨c4h1_0_pack_eq, c4h1_0_sync.down⟩⟩

theorem c2h1_0_pack_eq : c2h1_0_pack.val = c2h1_48_0 :=
  (c2h1_0_pack.property.trans (gatedVal_eq True.intro c2h1_0_comp)).trans c2h1_0_comp_eq

theorem c2h1_1_pack_eq : c2h1_1_pack.val = c2h1_48_1 :=
  (c2h1_1_pack.property.trans (gatedVal_eq True.intro c2h1_1_comp)).trans c2h1_1_comp_eq

theorem c2h1_2_pack_eq : c2h1_2_pack.val = c2h1_48_2 :=
  (c2h1_2_pack.property.trans (gatedVal_eq True.intro c2h1_2_comp)).trans c2h1_2_comp_eq

set_option maxHeartbeats 0 in
def b2_pack : { o : S2Band2Out // o = gatedVal True.intro (computeBand2_finPack c2h1_0_pack.val b2_k2_pack.val.base.ok b2_k4_pack.val.base b2_k5_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

def B2OkProp : Prop := b2_pack.val.ok2 = true

def b2_sync : PLift (b2_pack.val.ok2 = true) := ⟨by decide +kernel⟩

theorem b2_ok : B2OkProp := b2_sync.down

set_option maxHeartbeats 0 in
def b1_k3_pack : { o : S2B1H3Out // o = gatedVal True.intro (computeBand1_k3Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val b1_k2_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

def b1_k3_sync : PLift (b1_k3_pack.val.ok = true) :=
  ⟨by decide +kernel⟩

theorem b1_k3_pack_eq : b1_k3_pack.val = computeBand1_k3Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val b1_k2_pack.val :=
  b1_k3_pack.property.trans (gatedVal_eq True.intro (computeBand1_k3Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val b1_k2_pack.val))

def b1_k3_bar : PLift (b1_k3_pack.val = computeBand1_k3Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val b1_k2_pack.val ∧ b1_k3_pack.val.ok = true) :=
  ⟨⟨b1_k3_pack_eq, b1_k3_sync.down⟩⟩

set_option maxHeartbeats 0 in
def b1_pack : { o : S2Band1Out // o = gatedVal True.intro (computeBand1_finPack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val b1_k2_pack.val.base b1_k3_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

def B1OkProp : Prop := b1_pack.val.ok1 = true

def b1_sync : PLift (b1_pack.val.ok1 = true) := ⟨by decide +kernel⟩

end ExecMat
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section WaveExec
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def _DBF := buildDeltaBlkFast cachedFastCtx.val b1_pack.val b2_pack.val b4_pack.val
set_option maxHeartbeats 0 in
def baseShort0_pack :
    { z : ℤ // z = gatedVal True.intro (b1_pack.val.base1 + b2_pack.val.base2 + b4_pack.val.base4 -
      (scalarPenAt b1_pack.val b2_pack.val b4_pack.val jMin : ℤ)) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
end WaveExec
end T784G4.Stage2

end
