import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M30Stage2B03C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M31Stage2B03C02

noncomputable section

namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem oddK_lower_bound (sm : SplitMap) (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8)
    (U : ℕ) (hU : jMin ≤ U) :
    mainOddK sm k U - penOddK sm k U ≤
      ∑ vec : Fin k → Atom B,
        (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
          ramp (U : ℝ) (L : ℝ) (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by norm_num [L]
  have hspos : (0 : ℝ) < (sK k : ℝ) := by unfold sK; split_ifs <;> norm_num
  have hδnn : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hUge : (L : ℝ) + 2 * deltaK k ≤ (U : ℝ) := by
    have h1 : (L : ℝ) + 2 * deltaK k ≤ 10 := by
      unfold L deltaK eps1
      have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
      linarith
    have h2 : (10 : ℝ) ≤ (U : ℝ) := by
      have : 10 ≤ jMin := by decide
      exact_mod_cast (this.trans hU)
    linarith
  have hα : 0 ≤ alphaOddK k U ∧ alphaOddK k U ≤ 1 := by
    unfold alphaOddK mOddK
    exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (Int.fract_lt_one _)⟩
  have hV1 : (mOddK k U : ℝ) + alphaOddK k U = ((U : ℝ) - (k * off : ℝ) - deltaK k) / (sK k : ℝ) := by
    unfold alphaOddK; ring
  have hhsdiv : sK k * (off / sK k) = off := by unfold sK off r0 R; split_ifs <;> norm_num
  set qOff : ℕ := k * (off / sK k)
  have hqOff_nat : sK k * qOff = k * off := by
    dsimp [qOff]
    rw [← mul_assoc, mul_comm (sK k) k, mul_assoc, hhsdiv]
  have hqOff : (sK k : ℝ) * (qOff : ℝ) = ((k * off : ℕ) : ℝ) := by
    have h2 : ((sK k * qOff : ℕ) : ℝ) = ((k * off : ℕ) : ℝ) := by exact_mod_cast hqOff_nat
    simpa [Nat.cast_mul] using h2
  have hpt : ∀ vec : Fin k → Atom B,
      (∑ r ∈ range (k + 1),
        (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) - deltaK k) *
          ramp ((U : ℝ) - deltaK k) (L : ℝ)
            ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
          pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r) -
      ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
        ((1 - alphaOddK k U) *
          (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
           let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
           if 0 ≤ mOddK k U - S ∧ mOddK k U - S ≤ ls.length then pbPMF ls (mOddK k U - S).toNat else 0) +
         alphaOddK k U *
          (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
           let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
           if 0 ≤ mOddK k U + 1 - S ∧ mOddK k U + 1 - S ≤ ls.length then pbPMF ls (mOddK k U + 1 - S).toNat else 0)) ≤
      (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
        ramp (U : ℝ) (L : ℝ) (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) := by
    intro vec
    set ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
    have hlen : ls.length = k := List.length_ofFn
    have hl : ∀ t ∈ ls, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht
      rw [List.mem_ofFn] at ht
      rcases ht with ⟨i, rfl⟩
      exact thetaK_bounds sm k (vec i)
    set S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
    set u := ∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)
    have hsc := scaled_ramp_odd_lower (sK k : ℝ) hspos (U : ℝ) (L : ℝ) (deltaK k)
      hLpos.le hUge hδnn ls (by omega) hl
      ((qOff : ℤ) + S) u (by
        have he := tuple_log_err sm k hk1 hk8 vec
        have hmul : (sK k : ℝ) * (((qOff : ℤ) + S : ℤ) : ℝ) =
            ((k * off : ℕ) : ℝ) + (sK k : ℝ) * ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℝ) := by
          dsimp [S]
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add, hqOff]
        rw [mul_add, hmul]
        simpa [u, ls, mul_add, add_assoc] using he)
      ((qOff : ℤ) + mOddK k U) (alphaOddK k U) hα (by
        have h1 : (qOff : ℝ) = ((k * off : ℕ) : ℝ) / (sK k : ℝ) := by
          rw [eq_div_iff hspos.ne', mul_comm, hqOff]
        rw [Int.cast_add, Int.cast_natCast, h1, add_assoc, hV1, Nat.cast_mul]
        field_simp [hspos.ne']
        ring)
    have hdivL : ∀ a b : ℝ, a ≤ b → a / (L : ℝ) ≤ b / (L : ℝ) :=
      fun a b h => div_le_div_of_nonneg_right h hLpos.le
    have hscL := hdivL _ _ hsc
    have hR_eq : ∀ V v : ℝ, (max 0 (V - v) - max 0 (V - (L : ℝ) - v)) / (L : ℝ) = ramp V (L : ℝ) v :=
      fun _ _ => rfl
    have hlhs :
        (∑ r ∈ range (k + 1),
          (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) - deltaK k) *
            ramp ((U : ℝ) - deltaK k) (L : ℝ)
              ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
            pbPMF ls r) -
        ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
          ((1 - alphaOddK k U) *
            (if 0 ≤ mOddK k U - S ∧ mOddK k U - S ≤ ls.length then pbPMF ls (mOddK k U - S).toNat else 0) +
           alphaOddK k U *
            (if 0 ≤ mOddK k U + 1 - S ∧ mOddK k U + 1 - S ≤ ls.length then pbPMF ls (mOddK k U + 1 - S).toNat else 0)) =
        ((∑ r ∈ range (ls.length + 1),
          ((sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + r) - deltaK k) *
            (max 0 ((U : ℝ) - deltaK k - (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + r)) -
             max 0 ((U : ℝ) - deltaK k - (L : ℝ) - (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + r))) *
            pbPMF ls r) -
          (sK k : ℝ) * (U : ℝ) *
            (((((ls.length + 1) / 2 : ℕ) * (((ls.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((ls.length + 1 : ℕ) : ℝ)) *
            ((1 - alphaOddK k U) *
              (if 0 ≤ (qOff : ℤ) + mOddK k U - ((qOff : ℤ) + S) ∧
                  (qOff : ℤ) + mOddK k U - ((qOff : ℤ) + S) ≤ ls.length
               then pbPMF ls ((qOff : ℤ) + mOddK k U - ((qOff : ℤ) + S)).toNat else 0) +
             alphaOddK k U *
              (if 0 ≤ (qOff : ℤ) + mOddK k U + 1 - ((qOff : ℤ) + S) ∧
                  (qOff : ℤ) + mOddK k U + 1 - ((qOff : ℤ) + S) ≤ ls.length
               then pbPMF ls ((qOff : ℤ) + mOddK k U + 1 - ((qOff : ℤ) + S)).toNat else 0))) /
          (L : ℝ) := by
      rw [sub_div, Finset.sum_div, hlen]
      have hsub1 : (qOff : ℤ) + mOddK k U - ((qOff : ℤ) + S) = mOddK k U - S := by ring
      have hsub2 : (qOff : ℤ) + mOddK k U + 1 - ((qOff : ℤ) + S) = mOddK k U + 1 - S := by ring
      rw [hsub1, hsub2]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hcoord : (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + (r : ℝ)) =
            ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) := by
          dsimp [S]
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add, mul_add, hqOff]
          push_cast
          ring
        rw [hcoord, ← hR_eq]
        ring
      · unfold cDM
        ring
    have hrhs : u * ramp (U : ℝ) (L : ℝ) u =
        (u * (max 0 ((U : ℝ) - u) - max 0 ((U : ℝ) - (L : ℝ) - u))) / (L : ℝ) := by
      rw [← hR_eq]; ring
    rw [hlhs, hrhs]
    exact hscL
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → Atom B))) fun vec _ => hpt vec
  rw [Finset.sum_sub_distrib] at hsum
  have hmain_eq : mainOddK sm k U =
      ∑ vec : Fin k → Atom B, ∑ r ∈ range (k + 1),
        (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) - deltaK k) *
          ramp ((U : ℝ) - deltaK k) (L : ℝ)
            ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
          pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r :=
    sum_wK_eq_tuple_expectation sm k hk1 hk8
      (fun j => (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) *
        ramp ((U : ℝ) - deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ))
  have hpen_eq : penOddK sm k U =
      ∑ vec : Fin k → Atom B,
        ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
          ((1 - alphaOddK k U) *
            (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
             let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
             if 0 ≤ mOddK k U - S ∧ mOddK k U - S ≤ ls.length then pbPMF ls (mOddK k U - S).toNat else 0) +
           alphaOddK k U *
            (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
             let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
             if 0 ≤ mOddK k U + 1 - S ∧ mOddK k U + 1 - S ≤ ls.length then pbPMF ls (mOddK k U + 1 - S).toNat else 0)) := by
    unfold penOddK
    rw [wKInt_eq_pbPMF sm k hk1 hk8 (mOddK k U), wKInt_eq_pbPMF sm k hk1 hk8 (mOddK k U + 1),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hmain_eq, hpen_eq]
  exact hsum

theorem evenK_upper_bound (sm : SplitMap) (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8)
    (U : ℕ) (hU : jMin ≤ U) :
    ∑ vec : Fin k → Atom B,
        (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
          ramp (U : ℝ) (L : ℝ) (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) ≤
      mainEvenK sm k U + penEvenK sm k U + qPenEvenK sm k U := by
  have hk1 : 1 ≤ k := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by norm_num [L]
  have hspos : (0 : ℝ) < (sK k : ℝ) := by unfold sK; split_ifs <;> norm_num
  have hδnn : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have h2δ : 2 * deltaK k ≤ (L : ℝ) := by
    unfold L deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  have hUge : (L : ℝ) ≤ (U : ℝ) := by
    have : L ≤ jMin := by decide
    exact_mod_cast (this.trans hU)
  have hα : 0 ≤ alphaEvenK k U ∧ alphaEvenK k U ≤ 1 := by
    unfold alphaEvenK mEvenK
    exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (Int.fract_lt_one _)⟩
  have hV0 : (mEvenK k U : ℝ) + alphaEvenK k U =
      ((U : ℝ) - (k * off : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ) := by
    unfold alphaEvenK; ring
  have hhsdiv : sK k * (off / sK k) = off := by unfold sK off r0 R; split_ifs <;> norm_num
  set qOff : ℕ := k * (off / sK k)
  have hqOff_nat : sK k * qOff = k * off := by
    dsimp [qOff]
    rw [← mul_assoc, mul_comm (sK k) k, mul_assoc, hhsdiv]
  have hqOff : (sK k : ℝ) * (qOff : ℝ) = ((k * off : ℕ) : ℝ) := by
    have h2 : ((sK k * qOff : ℕ) : ℝ) = ((k * off : ℕ) : ℝ) := by exact_mod_cast hqOff_nat
    simpa [Nat.cast_mul] using h2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → Atom B))) fun vec _ =>
    evenK_pointwise_bound sm k hk2 hk8 U hU qOff hqOff hLpos hspos hδnn h2δ hUge hα hV0 vec
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hmain_eq : mainEvenK sm k U =
      ∑ vec : Fin k → Atom B, ∑ r ∈ range (k + 1),
        (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) + deltaK k) *
          ramp ((U : ℝ) + deltaK k) (L : ℝ)
            ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
          pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r :=
    sum_wK_eq_tuple_expectation sm k hk1 hk8
      (fun j => (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) *
        ramp ((U : ℝ) + deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ))
  have hpen_eq : penEvenK sm k U =
      ∑ vec : Fin k → Atom B,
        ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
          ((1 - alphaEvenK k U) *
            (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
             let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
             if 0 ≤ mEvenK k U - S ∧ mEvenK k U - S ≤ ls.length then pbPMF ls (mEvenK k U - S).toNat else 0) +
           alphaEvenK k U *
            (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
             let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
             if 0 ≤ mEvenK k U + 1 - S ∧ mEvenK k U + 1 - S ≤ ls.length then pbPMF ls (mEvenK k U + 1 - S).toNat else 0)) := by
    unfold penEvenK
    rw [wKInt_eq_pbPMF sm k hk1 hk8 (mEvenK k U), wKInt_eq_pbPMF sm k hk1 hk8 (mEvenK k U + 1),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hqpen_eq : qPenEvenK sm k U =
      ∑ vec : Fin k → Atom B,
        ((sK k : ℝ) ^ 2 * (k : ℝ) / (4 * (L : ℝ))) *
          (∑ r ∈ range (k + 1),
            (if U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) ∧
                k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1
             then (1 : ℝ) else 0) *
            pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r) := by
    unfold qPenEvenK
    have htr := sum_wK_eq_tuple_expectation sm k hk1 hk8
      (fun j => if U - L ≤ k * off + sK k * (j + k) ∧ k * off + sK k * j ≤ U + k * sK k + 1 then (1 : ℝ) else 0)
    have hsim : (∑ j ∈ range (nK k),
        if U - L ≤ k * off + sK k * (j + k) ∧ k * off + sK k * j ≤ U + k * sK k + 1 then wK sm k j else 0) =
        ∑ j ∈ range (nK k),
          (if U - L ≤ k * off + sK k * (j + k) ∧ k * off + sK k * j ≤ U + k * sK k + 1 then (1 : ℝ) else 0) * wK sm k j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsim, htr, Finset.mul_sum]
  rw [hmain_eq, hpen_eq, hqpen_eq]
  exact hsum

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand4_c24_sound (hok : computeBand4_c24.ok = true) :
    let sm := T784G4.Stage1.splitMap
    let x := computeBand4_c24
    (∀ i < L4h, (poly4 sm ^ 2).coeff i < 2 ^ 60) ∧
    (∀ i < L4h, (poly4 sm ^ 2).coeff (L4h + i) < 2 ^ 60) ∧
    (∀ i < L4h, (poly4 sm ^ 4).coeff i < 2 ^ 60) ∧
    (∀ i < L4h, (poly4 sm ^ 4).coeff (L4h + i) < 2 ^ 60) ∧
    x.c2_0 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 2).coeff i) ∧
    x.c2_1 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 2).coeff (L4h + i)) ∧
    x.c4_0 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 4).coeff i) ∧
    x.c4_1 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 4).coeff (L4h + i)) := by
  revert hok
  refine c24_elim_aux (fun x => x.ok = true →
    let sm := T784G4.Stage1.splitMap
    (∀ i < L4h, (poly4 sm ^ 2).coeff i < 2 ^ 60) ∧
    (∀ i < L4h, (poly4 sm ^ 2).coeff (L4h + i) < 2 ^ 60) ∧
    (∀ i < L4h, (poly4 sm ^ 4).coeff i < 2 ^ 60) ∧
    (∀ i < L4h, (poly4 sm ^ 4).coeff (L4h + i) < 2 ^ 60) ∧
    x.c2_0 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 2).coeff i) ∧
    x.c2_1 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 2).coeff (L4h + i)) ∧
    x.c4_0 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 4).coeff i) ∧
    x.c4_1 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 4).coeff (L4h + i))) ?_
  intro m0 m1 a2_1 m2 m3 a4_1 hm0_eq hm1_eq ha2_eq hm2_eq hm3_eq ha4_eq hok
  extract_lets sm
  rw [s2b4c24_ok] at hok
  simp only [Bool.and_eq_true] at hok
  rw [s2b4c24_c20, s2b4c24_c21, s2b4c24_c40, s2b4c24_c41]
  have hL4p : 0 < L4h := by decide
  have hc1_0 : c4h1_60_0 = word (2 ^ 60) L4h (fun i => (poly4 sm).coeff i) := by
    rw [show c4h1_60_0 = c4h1_chunk60 0 from rfl]
    exact (c4h1_chunk60_word 0).trans (congrArg (word (2 ^ 60) L4h) (funext fun i => by
      rw [Nat.zero_mul, Nat.zero_add, poly4_coeff_eq]))
  have hc1_1 : c4h1_60_1 = word (2 ^ 60) L4h (fun i => (poly4 sm).coeff (L4h + i)) := by
    rw [show c4h1_60_1 = c4h1_chunk60 1 from rfl]
    exact (c4h1_chunk60_word 1).trans (congrArg (word (2 ^ 60) L4h) (funext fun i => by
      rw [Nat.one_mul, poly4_coeff_eq]))
  have hm0 := certPair60_sound 135 (le_refl _) true L4h L4h (le_refl _) (le_refl _)
    _ _ (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _) (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _)
    (fun _ => rfl) c4h1_60_0 c4h1_60_0 hc1_0 hc1_0 (hm0_eq ▸ hok.1.1.1.1.1)
  have hm1 := certPair60_sound 135 (le_refl _) false L4h L4h (le_refl _) (le_refl _)
    _ _ (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _) (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _)
    (fun h => Bool.noConfusion h) c4h1_60_0 c4h1_60_1 hc1_0 hc1_1 (hm1_eq ▸ hok.1.1.1.1.2)
  rw [← hm0_eq] at hm0; rw [← hm1_eq] at hm1
  have ha2 := certAdd2W_sound 60 135 (by norm_num) (by norm_num) L4h L4h (le_refl _) (le_refl _) _ _
    (fun i hi => hm0.1 (L4h + i) (add_lt_two_mul hi)) (fun i hi => hm1.1 i (lt_two_mul_of_lt hi))
    m0.2.2 m1.2.1 hm0.2.2 hm1.2.1 (ha2_eq ▸ hok.1.1.1.2)
  rw [← ha2_eq] at ha2
  have hp2 : poly4 sm ^ 2 = poly4 sm * poly4 sm := by ring
  have hc2_0_f : ∀ i < L4h, (poly4 sm ^ 2).coeff i = conv (fun u => (poly4 sm).coeff u) (fun u => (poly4 sm).coeff u) L4h L4h i :=
    fun i hi => by rw [hp2]; exact poly_mul_c0 (poly4 sm) (poly4 sm) L4h i hL4p hi
  have hc2_1_f : ∀ i < L4h, (poly4 sm ^ 2).coeff (L4h + i) =
      conv (fun u => (poly4 sm).coeff u) (fun u => (poly4 sm).coeff u) L4h L4h (L4h + i) +
      2 * conv (fun u => (poly4 sm).coeff u) (fun u => (poly4 sm).coeff (L4h + u)) L4h L4h i :=
    fun i hi => by rw [hp2]; exact poly_mul_c1_symm (poly4 sm) L4h i hL4p hi
  have hc2_0_lt : ∀ i < L4h, (poly4 sm ^ 2).coeff i < 2 ^ 60 := fun i hi => by rw [hc2_0_f i hi]; exact hm0.1 i (lt_two_mul_of_lt hi)
  have hc2_1_lt : ∀ i < L4h, (poly4 sm ^ 2).coeff (L4h + i) < 2 ^ 60 := fun i hi => by rw [hc2_1_f i hi]; exact ha2.1 i hi
  have hc2_0 : m0.2.1 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 2).coeff i) := by
    rw [hm0.2.1]; apply word_congr; intro i hi; exact (hc2_0_f i hi).symm
  have hc2_1 : a2_1.2 = word (2 ^ 60) L4h (fun i => (poly4 sm ^ 2).coeff (L4h + i)) := by
    rw [ha2.2]; apply word_congr; intro i hi; exact (hc2_1_f i hi).symm
  have hm2 := certPair60_sound 135 (le_refl _) true L4h L4h (le_refl _) (le_refl _)
    _ _ hc2_0_lt hc2_0_lt (fun _ => rfl) m0.2.1 m0.2.1 hc2_0 hc2_0 (hm2_eq ▸ hok.1.1.2)
  have hm3 := certPair60_sound 135 (le_refl _) false L4h L4h (le_refl _) (le_refl _)
    _ _ hc2_0_lt hc2_1_lt (fun h => Bool.noConfusion h) m0.2.1 a2_1.2 hc2_0 hc2_1 (hm3_eq ▸ hok.1.2)
  rw [← hm2_eq] at hm2; rw [← hm3_eq] at hm3
  have ha4 := certAdd2W_sound 60 135 (by norm_num) (by norm_num) L4h L4h (le_refl _) (le_refl _) _ _
    (fun i hi => hm2.1 (L4h + i) (add_lt_two_mul hi)) (fun i hi => hm3.1 i (lt_two_mul_of_lt hi))
    m2.2.2 m3.2.1 hm2.2.2 hm3.2.1 (ha4_eq ▸ hok.2)
  rw [← ha4_eq] at ha4
  have hp4 : poly4 sm ^ 4 = poly4 sm ^ 2 * poly4 sm ^ 2 := by ring
  have hc4_0_f : ∀ i < L4h, (poly4 sm ^ 4).coeff i = conv (fun u => (poly4 sm ^ 2).coeff u) (fun u => (poly4 sm ^ 2).coeff u) L4h L4h i :=
    fun i hi => by rw [hp4]; exact poly_mul_c0 _ _ L4h i hL4p hi
  have hc4_1_f : ∀ i < L4h, (poly4 sm ^ 4).coeff (L4h + i) =
      conv (fun u => (poly4 sm ^ 2).coeff u) (fun u => (poly4 sm ^ 2).coeff u) L4h L4h (L4h + i) +
      2 * conv (fun u => (poly4 sm ^ 2).coeff u) (fun u => (poly4 sm ^ 2).coeff (L4h + u)) L4h L4h i :=
    fun i hi => by rw [hp4]; exact poly_mul_c1_symm _ L4h i hL4p hi
  exact ⟨hc2_0_lt, hc2_1_lt,
    fun i hi => by rw [hc4_0_f i hi]; exact hm2.1 i (lt_two_mul_of_lt hi),
    fun i hi => by rw [hc4_1_f i hi]; exact ha4.1 i hi,
    hc2_0, hc2_1,
    by rw [hm2.2.1]; apply word_congr; intro i hi; exact (hc4_0_f i hi).symm,
    by rw [ha4.2]; apply word_congr; intro i hi; exact (hc4_1_f i hi).symm⟩

end Band4SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundB
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand4_c678_sound (x : S2B4C24)
    (hc2_0_lt : ∀ i < L4h, (poly4 T784G4.Stage1.splitMap ^ 2).coeff i < 2 ^ 60)
    (hc2_1_lt : ∀ i < L4h, (poly4 T784G4.Stage1.splitMap ^ 2).coeff (L4h + i) < 2 ^ 60)
    (hc4_0_lt : ∀ i < L4h, (poly4 T784G4.Stage1.splitMap ^ 4).coeff i < 2 ^ 60)
    (hc4_1_lt : ∀ i < L4h, (poly4 T784G4.Stage1.splitMap ^ 4).coeff (L4h + i) < 2 ^ 60)
    (hc2_0 : x.c2_0 = word (2 ^ 60) L4h (fun i => (poly4 T784G4.Stage1.splitMap ^ 2).coeff i))
    (hc2_1 : x.c2_1 = word (2 ^ 60) L4h (fun i => (poly4 T784G4.Stage1.splitMap ^ 2).coeff (L4h + i)))
    (hc4_0 : x.c4_0 = word (2 ^ 60) L4h (fun i => (poly4 T784G4.Stage1.splitMap ^ 4).coeff i))
    (hc4_1 : x.c4_1 = word (2 ^ 60) L4h (fun i => (poly4 T784G4.Stage1.splitMap ^ 4).coeff (L4h + i)))
    (hok : (computeBand4_c678 x).ok = true) :
    let sm := T784G4.Stage1.splitMap
    let y := computeBand4_c678 x
    (∀ i < L4h, fk4 sm 6 i < 2 ^ 60) ∧
    (∀ i < L4h, fk4 sm 6 (L4h + i) < 2 ^ 60) ∧
    y.c6_0 = word (2 ^ 60) L4h (fun i => fk4 sm 6 i) ∧
    y.c6_1 = word (2 ^ 60) L4h (fun i => fk4 sm 6 (L4h + i)) ∧
    (∀ i < L4h, fk4 sm 7 i < 2 ^ 60) ∧
    (∀ i < 5 * R, fk4 sm 7 (L4h + i) < 2 ^ 60) ∧
    y.c7_0 = word (2 ^ 60) L4h (fun i => fk4 sm 7 i) ∧
    y.c7_1 = word (2 ^ 60) (5 * R) (fun i => fk4 sm 7 (L4h + i)) ∧
    (∀ i < 10 * R, fk4 sm 8 i < 2 ^ 60) ∧
    y.c8_0 = word (2 ^ 60) (10 * R) (fun i => fk4 sm 8 i) := by
  revert hok
  refine c678_elim_aux x (fun y => y.ok = true →
    let sm := T784G4.Stage1.splitMap
    (∀ i < L4h, fk4 sm 6 i < 2 ^ 60) ∧
    (∀ i < L4h, fk4 sm 6 (L4h + i) < 2 ^ 60) ∧
    y.c6_0 = word (2 ^ 60) L4h (fun i => fk4 sm 6 i) ∧
    y.c6_1 = word (2 ^ 60) L4h (fun i => fk4 sm 6 (L4h + i)) ∧
    (∀ i < L4h, fk4 sm 7 i < 2 ^ 60) ∧
    (∀ i < 5 * R, fk4 sm 7 (L4h + i) < 2 ^ 60) ∧
    y.c7_0 = word (2 ^ 60) L4h (fun i => fk4 sm 7 i) ∧
    y.c7_1 = word (2 ^ 60) (5 * R) (fun i => fk4 sm 7 (L4h + i)) ∧
    (∀ i < 10 * R, fk4 sm 8 i < 2 ^ 60) ∧
    y.c8_0 = word (2 ^ 60) (10 * R) (fun i => fk4 sm 8 i)) ?_
  intro m4 m5 m6 a6_1a a6_1 m7 m8 m9 a7_1a a7_1 m10
    hm4_eq hm5_eq hm6_eq ha6a_eq ha6_eq hm7_eq hm8_eq hm9_eq ha7a_eq ha7_eq hm10_eq hok
  extract_lets sm
  rw [s2b4c678_ok] at hok
  simp only [Bool.and_eq_true] at hok
  have hf := s2b4c678_fields (m4.1 && m5.1 && m6.1 && a6_1a.1 && a6_1.1 &&
    m7.1 && m8.1 && m9.1 && a7_1a.1 && a7_1.1 && m10.1) m4.2.1 a6_1.2 m7.2.1 a7_1.2 m10.2.1
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  have hL4p : 0 < L4h := by decide
  have hc1_0 : c4h1_60_0 = word (2 ^ 60) L4h (fun i => (poly4 sm).coeff i) := by
    rw [show c4h1_60_0 = c4h1_chunk60 0 from rfl]
    exact (c4h1_chunk60_word 0).trans (congrArg (word (2 ^ 60) L4h) (funext fun i => by
      rw [Nat.zero_mul, Nat.zero_add, poly4_coeff_eq]))
  have hc1_1 : c4h1_60_1 = word (2 ^ 60) L4h (fun i => (poly4 sm).coeff (L4h + i)) := by
    rw [show c4h1_60_1 = c4h1_chunk60 1 from rfl]
    exact (c4h1_chunk60_word 1).trans (congrArg (word (2 ^ 60) L4h) (funext fun i => by
      rw [Nat.one_mul, poly4_coeff_eq]))
  have hm4 := certPair60_sound 135 (le_refl _) false L4h L4h (le_refl _) (le_refl _)
    _ _ hc4_0_lt hc2_0_lt (fun h => Bool.noConfusion h) x.c4_0 x.c2_0 hc4_0 hc2_0 (hm4_eq ▸ hok.1.1.1.1.1.1.1.1.1.1)
  have hm5 := certPair60_sound 135 (le_refl _) false L4h L4h (le_refl _) (le_refl _)
    _ _ hc4_0_lt hc2_1_lt (fun h => Bool.noConfusion h) x.c4_0 x.c2_1 hc4_0 hc2_1 (hm5_eq ▸ hok.1.1.1.1.1.1.1.1.1.2)
  have hm6 := certPair60_sound 135 (le_refl _) false L4h L4h (le_refl _) (le_refl _)
    _ _ hc4_1_lt hc2_0_lt (fun h => Bool.noConfusion h) x.c4_1 x.c2_0 hc4_1 hc2_0 (hm6_eq ▸ hok.1.1.1.1.1.1.1.1.2)
  rw [← hm4_eq] at hm4; rw [← hm5_eq] at hm5; rw [← hm6_eq] at hm6
  have ha6a := certAddW_sound 60 135 (by norm_num) (by norm_num) L4h L4h (le_refl _) (le_refl _) _ _
    (fun i hi => hm4.1 (L4h + i) (add_lt_two_mul_b hi)) (fun i hi => hm5.1 i (lt_two_mul_of_lt_b hi))
    m4.2.2 m5.2.1 hm4.2.2 hm5.2.1 (ha6a_eq ▸ hok.1.1.1.1.1.1.1.2)
  rw [← ha6a_eq] at ha6a
  have ha6 := certAddW_sound 60 135 (by norm_num) (by norm_num) L4h L4h (le_refl _) (le_refl _) _ _
    ha6a.1 (fun i hi => hm6.1 i (lt_two_mul_of_lt_b hi)) a6_1a.2 m6.2.1 ha6a.2 hm6.2.1 (ha6_eq ▸ hok.1.1.1.1.1.1.2)
  rw [← ha6_eq] at ha6
  have hp6 : poly4 sm ^ 6 = poly4 sm ^ 4 * poly4 sm ^ 2 := by ring
  have hc6_0_f : ∀ i < L4h, fk4 sm 6 i = conv (fun u => (poly4 sm ^ 4).coeff u) (fun u => (poly4 sm ^ 2).coeff u) L4h L4h i :=
    fun i hi => by unfold fk4; rw [hp6]; exact poly_mul_c0 _ _ L4h i hL4p hi
  have hc6_1_f : ∀ i < L4h, fk4 sm 6 (L4h + i) =
      conv (fun u => (poly4 sm ^ 4).coeff u) (fun u => (poly4 sm ^ 2).coeff u) L4h L4h (L4h + i) +
      conv (fun u => (poly4 sm ^ 4).coeff u) (fun u => (poly4 sm ^ 2).coeff (L4h + u)) L4h L4h i +
      conv (fun u => (poly4 sm ^ 4).coeff (L4h + u)) (fun u => (poly4 sm ^ 2).coeff u) L4h L4h i :=
    fun i hi => by unfold fk4; rw [hp6]; exact poly_mul_c1 _ _ L4h i hL4p hi
  have hc6_0_lt : ∀ i < L4h, fk4 sm 6 i < 2 ^ 60 := fun i hi => by rw [hc6_0_f i hi]; exact hm4.1 i (lt_two_mul_of_lt_b hi)
  have hc6_1_lt : ∀ i < L4h, fk4 sm 6 (L4h + i) < 2 ^ 60 := fun i hi => by rw [hc6_1_f i hi]; exact ha6.1 i hi
  have hc6_0 : m4.2.1 = word (2 ^ 60) L4h (fun i => fk4 sm 6 i) := by rw [hm4.2.1]; apply word_congr; intro i hi; exact (hc6_0_f i hi).symm
  have hc6_1 : a6_1.2 = word (2 ^ 60) L4h (fun i => fk4 sm 6 (L4h + i)) := by rw [ha6.2]; apply word_congr; intro i hi; exact (hc6_1_f i hi).symm
  have hm7 := certPair60_sound 135 (le_refl _) false L4h L4h (le_refl _) (le_refl _)
    _ _ hc6_0_lt (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _) (fun h => Bool.noConfusion h) m4.2.1 c4h1_60_0 hc6_0 hc1_0 (hm7_eq ▸ hok.1.1.1.1.1.2)
  have hm8 := certPair60_sound 5 (by norm_num) false L4h L4h (by decide) (by decide)
    _ _ hc6_0_lt (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _) (fun h => Bool.noConfusion h) m4.2.1 c4h1_60_1 hc6_0 hc1_1 (hm8_eq ▸ hok.1.1.1.1.2)
  have hm9 := certPair60_sound 5 (by norm_num) false L4h L4h (by decide) (by decide)
    _ _ hc6_1_lt (fun i _ => by rw [poly4_coeff_eq]; exact hat4_lt_60 sm _) (fun h => Bool.noConfusion h) a6_1.2 c4h1_60_0 hc6_1 hc1_0 (hm9_eq ▸ hok.1.1.1.2)
  rw [← hm7_eq] at hm7; rw [← hm8_eq] at hm8; rw [← hm9_eq] at hm9
  have ha7a := certAddW_sound 60 5 (by norm_num) (by norm_num) L4h (5 * R) (by decide) (le_refl _) _ _
    (fun i hi => hm7.1 (L4h + i) (add_lt_two_mul_b hi)) (fun i hi => hm8.1 i (lt_two_mul_of_le_b (by decide) hi))
    m7.2.2 m8.2.1 hm7.2.2 hm8.2.1 (ha7a_eq ▸ hok.1.1.2)
  rw [← ha7a_eq] at ha7a
  have ha7 := certAddW_sound 60 5 (by norm_num) (by norm_num) (5 * R) (5 * R) (le_refl _) (le_refl _) _ _
    ha7a.1 (fun i hi => hm9.1 i (lt_two_mul_of_le_b (by decide) hi)) a7_1a.2 m9.2.1 ha7a.2 hm9.2.1 (ha7_eq ▸ hok.1.2)
  rw [← ha7_eq] at ha7
  have hp7 : poly4 sm ^ 7 = poly4 sm ^ 6 * poly4 sm := by ring
  have hc7_0_f : ∀ i < L4h, fk4 sm 7 i = conv (fun u => fk4 sm 6 u) (fun u => (poly4 sm).coeff u) L4h L4h i :=
    fun i hi => by unfold fk4; rw [hp7]; exact poly_mul_c0 _ _ L4h i hL4p hi
  have hc7_1_f : ∀ i < 5 * R, fk4 sm 7 (L4h + i) =
      conv (fun u => fk4 sm 6 u) (fun u => (poly4 sm).coeff u) L4h L4h (L4h + i) +
      conv (fun u => fk4 sm 6 u) (fun u => (poly4 sm).coeff (L4h + u)) (5 * R) (5 * R) i +
      conv (fun u => fk4 sm 6 (L4h + u)) (fun u => (poly4 sm).coeff u) (5 * R) (5 * R) i := by
    intro i hi; unfold fk4; rw [hp7]
    rw [poly_mul_c1 _ _ L4h i hL4p (lt_of_lt_of_le hi (by decide)),
      conv_trunc_prefix _ _ L4h (5 * R) i (by decide) hi,
      conv_trunc_prefix _ _ L4h (5 * R) i (by decide) hi]
  have hm10 := certPair60_sound 10 (by norm_num) true L4h L4h (by decide) (by decide)
    _ _ hc4_0_lt hc4_0_lt (fun _ => rfl) x.c4_0 x.c4_0 hc4_0 hc4_0 (hm10_eq ▸ hok.2)
  rw [← hm10_eq] at hm10
  have hp8 : poly4 sm ^ 8 = poly4 sm ^ 4 * poly4 sm ^ 4 := by ring
  have hc8_0_f : ∀ i < 10 * R, fk4 sm 8 i = conv (fun u => (poly4 sm ^ 4).coeff u) (fun u => (poly4 sm ^ 4).coeff u) (10 * R) (10 * R) i :=
    fun i hi => by unfold fk4; rw [hp8, poly_mul_c0 _ _ (10 * R) i (by decide) hi]
  exact ⟨hc6_0_lt, hc6_1_lt, hc6_0, hc6_1,
    fun i hi => by rw [hc7_0_f i hi]; exact hm7.1 i (lt_two_mul_of_lt_b hi),
    fun i hi => by rw [hc7_1_f i hi]; exact ha7.1 i hi,
    by rw [hm7.2.1]; apply word_congr; intro i hi; exact (hc7_0_f i hi).symm,
    by rw [ha7.2]; apply word_congr; intro i hi; exact (hc7_1_f i hi).symm,
    fun i hi => by rw [hc8_0_f i hi]; exact hm10.1 i (lt_two_mul_of_le_b (by decide) hi),
    by rw [hm10.2.1]; apply word_congr; intro i hi; exact (hc8_0_f i hi).symm⟩

theorem computeBand4_packBase_sound (y : S2B4C678) (okPrev : Bool)
    (h60_lt : ∀ i < L4h, fk4 T784G4.Stage1.splitMap 6 i < 2 ^ 60)
    (h61_lt : ∀ i < L4h, fk4 T784G4.Stage1.splitMap 6 (L4h + i) < 2 ^ 60)
    (hc6_0 : y.c6_0 = word (2 ^ 60) L4h (fun i => fk4 T784G4.Stage1.splitMap 6 i))
    (hc6_1 : y.c6_1 = word (2 ^ 60) L4h (fun i => fk4 T784G4.Stage1.splitMap 6 (L4h + i)))
    (h70_lt : ∀ i < L4h, fk4 T784G4.Stage1.splitMap 7 i < 2 ^ 60)
    (h71_lt : ∀ i < 5 * R, fk4 T784G4.Stage1.splitMap 7 (L4h + i) < 2 ^ 60)
    (hc7_0 : y.c7_0 = word (2 ^ 60) L4h (fun i => fk4 T784G4.Stage1.splitMap 7 i))
    (hc7_1 : y.c7_1 = word (2 ^ 60) (5 * R) (fun i => fk4 T784G4.Stage1.splitMap 7 (L4h + i)))
    (h80_lt : ∀ i < 10 * R, fk4 T784G4.Stage1.splitMap 8 i < 2 ^ 60)
    (hc8_0 : y.c8_0 = word (2 ^ 60) (10 * R) (fun i => fk4 T784G4.Stage1.splitMap 8 i))
    (hok : (computeBand4_packBase y okPrev).ok4 = true) :
    Band4Sound (computeBand4_packBase y okPrev) := by
  revert hok
  refine packBase_elim_aux y okPrev (fun z => z.ok4 = true → Band4Sound z) ?_
  intro pre6 w6Raw w7Raw w6c w7c w8c pq6_0 pq6_1 b6 pq7_0 b7
    hpre6 hw6Raw hw7Raw hw6c hw7c hw8c hpq6_0 hpq6_1 hb6 hpq7_0 hb7 hok
  set sm := T784G4.Stage1.splitMap
  rw [s2band4_ok4] at hok
  simp only [Bool.and_eq_true] at hok
  unfold Band4Sound
  have hf := s2band4_fields (okPrev && y.ok && w6c.1 && w7c.1 && w8c.1) ((b7 : ℤ) - (b6 : ℤ)) w6c.2 w7c.2 w8c.2
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  have hpre6_eq : pre6 = winOff6 - L4h := hpre6
  have hpre6_le_nat : winOff6 - L4h ≤ L4h := by decide
  have hpre6_add_nat : (winOff6 - L4h) + winLen4 ≤ L4h := by decide
  have hpre6_add0_nat : (winOff6 - L4h) + winLen4 ≤ L4h + 0 := by decide
  have hL4_le_w6 : L4h ≤ winOff6 := by decide
  have hsum6_nat : winOff6 = L4h + (winOff6 - L4h) := by decide
  have hw6_raw : w6Raw = word (2 ^ 60) winLen4 (fun c => fk4 sm 6 (winOff6 + c)) := by
    rw [hw6Raw, slice2ChunksW_sound 60 L4h 0 pre6 winLen4 (hpre6_eq ▸ hpre6_le_nat) (hpre6_eq ▸ hpre6_add0_nat)
      _ (fun _ => 0) h61_lt (fun _ h => by omega) _ _ hc6_1 (word_zero _ 0 (fun _ h => absurd h (Nat.not_lt_zero _))).symm]
    apply word_congr; intro c hc
    have hlt : pre6 + c < L4h := by rw [hpre6_eq]; omega
    rw [ite_eq_left hlt]; exact congrArg (fk4 sm 6) (by rw [hpre6_eq]; omega)
  have hw6 := packWin16_sound 60 36 22 true winLen4 winLen4 (by norm_num) (by norm_num) (by norm_num)
    (le_refl _) (by decide) _ (fun c hc => by
      have h := h61_lt (pre6 + c) (by rw [hpre6_eq]; omega)
      rwa [show L4h + (pre6 + c) = winOff6 + c by rw [hpre6_eq]; omega] at h)
    w6Raw hw6_raw (hw6c ▸ hok.1.1.2)
  rw [← hw6c] at hw6
  have hw7_raw : w7Raw = word (2 ^ 60) winLen4 (fun c => fk4 sm 7 (winOff7 + c)) := by
    rw [hw7Raw, slice2ChunksW_sound 60 L4h (5 * R) winOff7 winLen4 (by decide) (by decide) _ _
      h70_lt h71_lt _ _ hc7_0 hc7_1]
    apply word_congr; intro c hc
    split_ifs with hlt
    · rfl
    · exact congrArg (fk4 sm 7) (by omega)
  have hw7 := packWin16_sound 60 32 26 false winLen4 winLen4 (by norm_num) (by norm_num) (by norm_num)
    (le_refl _) (by decide) _ (fun c hc => by
      by_cases hlt : winOff7 + c < L4h
      · exact h70_lt _ hlt
      · have h2 := h71_lt (winOff7 + c - L4h) (by have : winOff7 + winLen4 ≤ L4h + 5 * R := (by decide); omega)
        rwa [show L4h + (winOff7 + c - L4h) = winOff7 + c by omega] at h2)
    w7Raw hw7_raw (hw7c ▸ hok.1.2)
  rw [← hw7c] at hw7
  have hw8 := packWin16_sound 60 32 32 true winLen8 (10 * R) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) _ h80_lt y.c8_0 hc8_0 (hw8c ▸ hok.2)
  rw [← hw8c] at hw8
  refine ⟨fun c hc => by rw [show pShift6 = 22 by decide]; exact hw6 c hc,
          fun c hc => by rw [show pShift7 = 26 by decide]; exact hw7 c hc,
          fun c hc => by rw [show pShift8 = 32 by decide]; exact hw8 c hc, ?_⟩
  have hpq6_0_s := pqWordW_sound 60 L4h (by norm_num) (by decide) (by decide) _ h60_lt y.c6_0 hc6_0
  rw [← hpq6_0] at hpq6_0_s
  have hc6_1_tr := b4_trunc_aux L4h pre6 (hpre6_eq ▸ hpre6_le_nat) y.c6_1
    (fun i => fk4 sm 6 (L4h + i)) h61_lt hc6_1
  have hpre6_div4 : 4 ∣ pre6 := hpre6_eq ▸ (by decide : 4 ∣ winOff6 - L4h)
  have hpre6_cap : pre6 ≤ 14000000 := hpre6_eq ▸ (by decide : winOff6 - L4h ≤ 14000000)
  have hpq6_1_s := pqWordW_sound 60 pre6 (by norm_num) hpre6_div4 hpre6_cap _
    (fun i hi => h61_lt i (lt_of_lt_of_le hi (hpre6_eq ▸ hpre6_le_nat))) _ hc6_1_tr
  rw [← hpq6_1] at hpq6_1_s
  have hb6_0 := pqBaseTerm_even_ge 6 140 4 36 (6 * off) L4h (fun i => fk4 sm 6 i)
  rw [← hpq6_0_s.1, ← hpq6_0_s.2] at hb6_0
  have hb6_1 := pqBaseTerm_even_ge 6 140 4 36 (6 * off + 4 * L4h) pre6 (fun i => fk4 sm 6 (L4h + i))
  rw [← hpq6_1_s.1, ← hpq6_1_s.2] at hb6_1
  have hb6_ramp := baseRamp48_even_ge sm 6 4 36 22 winOff6 w6c.2 (Or.inr (Or.inr rfl)) (by decide) (by norm_num) (by decide) (by decide)
    (fun c hc => by
      unfold fK; simp only [show ¬ (6 ≤ 3) by norm_num, show ¬ (6 ≤ 5) by norm_num, ↓reduceIte]
      exact hw6 c (lt_of_le_of_lt hc (by decide)))
    (by decide)
  have hsp6 := mainEvenK_split_base sm 6 4 winOff6 (by decide) (by norm_num) (by decide) (by decide)
  have h6_sum := band4_b6_sum_aux sm L4h pre6 winOff6 (hpre6_eq ▸ hsum6_nat)
  have h6_tot : (cK 6 : ℝ) * mainEvenK sm 6 jMin ≤ (b6 : ℝ) := by
    have hc6 : (cK 6 : ℕ) = 140 := by decide
    have hsh6 : shK 6 = 36 := by decide
    rw [hc6, hsh6] at hb6_ramp
    have hadd_6 := add_le_add (add_le_add hb6_0 hb6_1) hb6_ramp
    have hnat_add : ∀ a b : ℕ, ((Nat.add a b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := fun a b => Nat.cast_add a b
    rw [hb6, hnat_add, hnat_add, hsp6, mul_add, h6_sum, mul_add, hc6]
    exact le_trans (le_of_eq (by ring)) hadd_6
  have hw7_le_L4 : winOff7 ≤ L4h := by decide
  have hw7_div4 : 4 ∣ winOff7 := by decide
  have hw7_cap : winOff7 ≤ 14000000 := by decide
  have hc7_0_tr := b4_trunc_aux L4h winOff7 hw7_le_L4 y.c7_0
    (fun i => fk4 sm 7 i) h70_lt hc7_0
  have hpq7_0_s := pqWordW_sound 60 winOff7 (by norm_num) hw7_div4 hw7_cap (fun i => fk4 sm 7 i)
    (fun i hi => h70_lt i (lt_of_lt_of_le hi hw7_le_L4)) _ hc7_0_tr
  rw [← hpq7_0] at hpq7_0_s
  have hb7_0 := pqBaseTerm_odd_le 7 120 4 42 (7 * off) winOff7 (fun i => fk4 sm 7 i) (by norm_num) (by decide)
  rw [← hpq7_0_s.1, ← hpq7_0_s.2] at hb7_0
  have hb7_ramp := baseRamp48_odd_le sm 7 4 32 26 winOff7 w7c.2 (Or.inr (Or.inr rfl)) (by decide) (by norm_num) (by decide) (by decide)
    (fun c hc => by
      unfold fK; simp only [show ¬ (7 ≤ 3) by norm_num, show ¬ (7 ≤ 5) by norm_num, ↓reduceIte]
      exact (hw7 c (lt_of_le_of_lt hc (by decide))).1)
    (by decide)
  have hsp7 := mainOddK_split_base sm 7 4 winOff7 (by decide) (by norm_num) (by decide) (by decide)
  have h7_tot : (b7 : ℝ) ≤ (cK 7 : ℝ) * mainOddK sm 7 jMin := by
    have hc7 : (cK 7 : ℕ) = 120 := by decide
    have hsh7 : shK 7 = 42 := by decide
    rw [hc7, hsh7] at hb7_ramp
    have h7eq := band4_b7_sum_aux sm winOff7
    have hadd_7 := add_le_add hb7_0 hb7_ramp
    have hnat_add : ∀ a b : ℕ, ((Nat.add a b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := fun a b => Nat.cast_add a b
    rw [hb7, hnat_add, hsp7, mul_add, hc7, h7eq]
    exact le_trans hadd_7 (le_of_eq (by ring))
  rw [mainEvenK_8_jMin_zero sm, mul_zero, sub_zero]
  push_cast
  exact sub_le_sub h7_tot h6_tot

end Band4SoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_c2h1_48_0_word :
    c2h1_48_0 = word (2 ^ 48) L2h (fun i => (poly2 T784G4.Stage1.splitMap).coeff i) :=
  (b2_c2h1_48_0_def.trans (b2_c2h1_word 0)).trans
    (b2_word_coeff_zero (2 ^ 48) L2h (poly2 T784G4.Stage1.splitMap))

theorem sqr4_chunks48 (P : ℕ[X]) (c0 c1 c2 c3 : ℕ)
    (h0_lt : ∀ i < L2h, P.coeff i < 2 ^ 48)
    (h1_lt : ∀ i < L2h, P.coeff (L2h + i) < 2 ^ 48)
    (h2_lt : ∀ i < L2h, P.coeff (2 * L2h + i) < 2 ^ 48)
    (h3_lt : ∀ i < 110 * R, P.coeff (3 * L2h + i) < 2 ^ 48)
    (hc0 : c0 = word (2 ^ 48) L2h (fun i => P.coeff i))
    (hc1 : c1 = word (2 ^ 48) L2h (fun i => P.coeff (L2h + i)))
    (hc2 : c2 = word (2 ^ 48) L2h (fun i => P.coeff (2 * L2h + i)))
    (hc3 : c3 = word (2 ^ 48) (110 * R) (fun i => P.coeff (3 * L2h + i)))
    (m0 m1 m2 m3 m4 m5 : Bool × ℕ × ℕ)
    (hm0 : m0 = certPair48 316 true c0 c0) (hm1 : m1 = certPair48 316 false c0 c1)
    (hm2 : m2 = certPair48 316 false c0 c2) (hm3 : m3 = certPair48 110 false c0 c3)
    (hm4 : m4 = certPair48 316 true c1 c1) (hm5 : m5 = certPair48 110 false c1 c2)
    (a1 a2a a2 a3a a3b a3 : Bool × ℕ)
    (ha1 : a1 = certAdd2W 48 316 m0.2.2 m1.2.1)
    (ha2a : a2a = certAdd2W 48 316 m4.2.1 m1.2.2) (ha2 : a2 = certAdd2W 48 316 a2a.2 m2.2.1)
    (ha3a : a3a = certAdd2W 48 110 m4.2.2 m2.2.2) (ha3b : a3b = certAdd2W 48 110 a3a.2 m3.2.1)
    (ha3 : a3 = certAdd2W 48 110 a3b.2 m5.2.1)
    (hoks : m0.1 = true ∧ m1.1 = true ∧ m2.1 = true ∧ m3.1 = true ∧ m4.1 = true ∧ m5.1 = true ∧
      a1.1 = true ∧ a2a.1 = true ∧ a2.1 = true ∧ a3a.1 = true ∧ a3b.1 = true ∧ a3.1 = true) :
    (∀ i < L2h, (P ^ 2).coeff i < 2 ^ 48) ∧
    (∀ i < L2h, (P ^ 2).coeff (L2h + i) < 2 ^ 48) ∧
    (∀ i < L2h, (P ^ 2).coeff (2 * L2h + i) < 2 ^ 48) ∧
    (∀ i < 110 * R, (P ^ 2).coeff (3 * L2h + i) < 2 ^ 48) ∧
    m0.2.1 = word (2 ^ 48) L2h (fun i => (P ^ 2).coeff i) ∧
    a1.2 = word (2 ^ 48) L2h (fun i => (P ^ 2).coeff (L2h + i)) ∧
    a2.2 = word (2 ^ 48) L2h (fun i => (P ^ 2).coeff (2 * L2h + i)) ∧
    a3.2 = word (2 ^ 48) (110 * R) (fun i => (P ^ 2).coeff (3 * L2h + i)) := by
  have hL2 : L2h = 316 * R := rfl
  have hL2p : 0 < L2h := by decide
  have h110_le : 110 * R ≤ L2h := by decide
  have s0 := certPair48_sound 316 (le_refl _) true L2h L2h (le_refl _) (le_refl _) _ _ h0_lt h0_lt (fun _ => rfl) c0 c0 hc0 hc0 (hm0 ▸ hoks.1)
  have s1 := certPair48_sound 316 (le_refl _) false L2h L2h (le_refl _) (le_refl _) _ _ h0_lt h1_lt (fun h => Bool.noConfusion h) c0 c1 hc0 hc1 (hm1 ▸ hoks.2.1)
  have s2 := certPair48_sound 316 (le_refl _) false L2h L2h (le_refl _) (le_refl _) _ _ h0_lt h2_lt (fun h => Bool.noConfusion h) c0 c2 hc0 hc2 (hm2 ▸ hoks.2.2.1)
  have s3 := certPair48_sound 110 (by norm_num) false L2h (110 * R) h110_le (le_refl _) _ _ h0_lt h3_lt (fun h => Bool.noConfusion h) c0 c3 hc0 hc3 (hm3 ▸ hoks.2.2.2.1)
  have s4 := certPair48_sound 316 (le_refl _) true L2h L2h (le_refl _) (le_refl _) _ _ h1_lt h1_lt (fun _ => rfl) c1 c1 hc1 hc1 (hm4 ▸ hoks.2.2.2.2.1)
  have s5 := certPair48_sound 110 (by norm_num) false L2h L2h h110_le h110_le _ _ h1_lt h2_lt (fun h => Bool.noConfusion h) c1 c2 hc1 hc2 (hm5 ▸ hoks.2.2.2.2.2.1)
  rw [← hm0, ← hL2] at s0; rw [← hm1, ← hL2] at s1; rw [← hm2, ← hL2] at s2
  rw [← hm3] at s3; rw [← hm4, ← hL2] at s4; rw [← hm5] at s5
  have t1 := certAdd2W_sound 48 316 (by norm_num) (by norm_num) L2h L2h (le_refl _) (le_refl _) _ _
    (fun i hi => s0.1 (L2h + i) (by omega)) (fun i hi => s1.1 i (by omega)) m0.2.2 m1.2.1 s0.2.2 s1.2.1 (ha1 ▸ hoks.2.2.2.2.2.2.1)
  rw [← ha1, ← hL2] at t1
  have t2a := certAdd2W_sound 48 316 (by norm_num) (by norm_num) L2h L2h (le_refl _) (le_refl _) _ _
    (fun i hi => s4.1 i (by omega)) (fun i hi => s1.1 (L2h + i) (by omega)) m4.2.1 m1.2.2 s4.2.1 s1.2.2 (ha2a ▸ hoks.2.2.2.2.2.2.2.1)
  rw [← ha2a, ← hL2] at t2a
  have t2 := certAdd2W_sound 48 316 (by norm_num) (by norm_num) L2h L2h (le_refl _) (le_refl _) _ _
    t2a.1 (fun i hi => s2.1 i (by omega)) a2a.2 m2.2.1 t2a.2 s2.2.1 (ha2 ▸ hoks.2.2.2.2.2.2.2.2.1)
  rw [← ha2, ← hL2] at t2
  have t3a := certAdd2W_sound 48 110 (by norm_num) (by norm_num) L2h L2h h110_le h110_le _ _
    (fun i hi => s4.1 (L2h + i) (by rw [hL2] at hi; omega)) (fun i hi => s2.1 (L2h + i) (by rw [hL2] at hi; omega))
    m4.2.2 m2.2.2 s4.2.2 s2.2.2 (ha3a ▸ hoks.2.2.2.2.2.2.2.2.2.1)
  rw [← ha3a] at t3a
  have t3b := certAdd2W_sound 48 110 (by norm_num) (by norm_num) (110 * R) (110 * R) (le_refl _) (le_refl _) _ _
    t3a.1 (fun i hi => s3.1 i (by omega)) a3a.2 m3.2.1 t3a.2 s3.2.1 (ha3b ▸ hoks.2.2.2.2.2.2.2.2.2.2.1)
  rw [← ha3b] at t3b
  have t3 := certAdd2W_sound 48 110 (by norm_num) (by norm_num) (110 * R) (110 * R) (le_refl _) (le_refl _) _ _
    t3b.1 (fun i hi => s5.1 i (by omega)) a3b.2 m5.2.1 t3b.2 s5.2.1 (ha3 ▸ hoks.2.2.2.2.2.2.2.2.2.2.2)
  rw [← ha3] at t3
  have f0 : ∀ i < L2h, (P ^ 2).coeff i = conv (fun u => P.coeff u) (fun u => P.coeff u) L2h L2h i :=
    fun i hi => by rw [sq]; exact b2_poly_mul_c0 P P L2h i hL2p hi
  have f1 : ∀ i < L2h, (P ^ 2).coeff (L2h + i) =
      conv (fun u => P.coeff u) (fun u => P.coeff u) L2h L2h (L2h + i) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (L2h + u)) L2h L2h i :=
    fun i hi => by rw [sq]; exact b2_poly_mul_c1_symm P L2h i hL2p hi
  have f2 : ∀ i < L2h, (P ^ 2).coeff (2 * L2h + i) =
      (conv (fun u => P.coeff (L2h + u)) (fun u => P.coeff (L2h + u)) L2h L2h i +
       2 * conv (fun u => P.coeff u) (fun u => P.coeff (L2h + u)) L2h L2h (L2h + i)) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (2 * L2h + u)) L2h L2h i :=
    fun i hi => by rw [sq]; exact poly_mul_c2_symm P L2h i hL2p hi
  have f3 : ∀ i < 110 * R, (P ^ 2).coeff (3 * L2h + i) =
      ((conv (fun u => P.coeff (L2h + u)) (fun u => P.coeff (L2h + u)) L2h L2h (L2h + i) +
        2 * conv (fun u => P.coeff u) (fun u => P.coeff (2 * L2h + u)) L2h L2h (L2h + i)) +
       2 * conv (fun u => P.coeff u) (fun u => P.coeff (3 * L2h + u)) (110 * R) (110 * R) i) +
      2 * conv (fun u => P.coeff (L2h + u)) (fun u => P.coeff (2 * L2h + u)) (110 * R) (110 * R) i := by
    intro i hi; rw [sq]
    rw [poly_mul_c3_symm P L2h i hL2p (lt_of_lt_of_le hi h110_le),
      b2_conv_trunc_prefix _ _ L2h (110 * R) i h110_le hi,
      b2_conv_trunc_prefix _ _ L2h (110 * R) i h110_le hi]
  refine ⟨fun i hi => by rw [f0 i hi]; exact s0.1 i (by omega),
          fun i hi => by rw [f1 i hi]; exact t1.1 i hi,
          fun i hi => by rw [f2 i hi]; exact t2.1 i hi,
          fun i hi => by rw [f3 i hi]; exact t3.1 i hi,
          by rw [s0.2.1]; apply word_congr; intro i hi; exact (f0 i hi).symm,
          by rw [t1.2]; apply word_congr; intro i hi; exact (f1 i hi).symm,
          by rw [t2.2]; apply word_congr; intro i hi; exact (f2 i hi).symm,
          by rw [t3.2]; apply word_congr; intro i hi; exact (f3 i hi).symm⟩

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A1
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_m3A_soundP_aux (P : ℕ[X]) (h2 : S2B1H2)
    (h2lt : ∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36)
    (hw20 : h2.h0 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i))
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)))
    (hw24 : h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)))
    (hlt0 : ∀ i < L1h, P.coeff i < 2 ^ 36)
    (hlt1 : ∀ i < L1h, P.coeff (L1h + i) < 2 ^ 36)
    (hlt2 : ∀ i < L1h, P.coeff (2 * L1h + i) < 2 ^ 36)
    (hlt3 : ∀ i < L1h, P.coeff (3 * L1h + i) < 2 ^ 36)
    (hlt4 : ∀ i < L1h, P.coeff (4 * L1h + i) < 2 ^ 36)
    (hlt5 : ∀ i < L1h, P.coeff (5 * L1h + i) < 2 ^ 36)
    (x0 x1 x2 x3 x4 x5 : ℕ)
    (hx0 : x0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : x1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : x2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : x3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : x4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : x5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (k04 k13 k22 k31 k40 k05 k14 k23 : Bool × ℕ × ℕ)
    (hk04 : k04 = certPair36 400 false h2.h0 x4)
    (hk13 : k13 = certPair36 400 false h2.h1 x3)
    (hk22 : k22 = certPair36 400 false h2.h2 x2)
    (hk31 : k31 = certPair36 400 false h2.h3 x1)
    (hk40 : k40 = certPair36 400 false h2.h4 x0)
    (hk05 : k05 = certPair36 400 false h2.h0 x5)
    (hk14 : k14 = certPair36 400 false h2.h1 x4)
    (hk23 : k23 = certPair36 400 false h2.h2 x3)
    (hok : (k04.1 && k13.1 && k22.1 && k31.1 && k40.1 && k05.1 && k14.1 && k23.1) = true) :
    M3ASpecP P (S2B1M3A.mk (k04.1 && k13.1 && k22.1 && k31.1 && k40.1 && k05.1 && k14.1 && k23.1)
      k04.2 k13.2 k22.2 k31.2 k40.2 k05.2 k14.2 k23.2) := by
  have ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := b1_and8 hok
  have h20 : ∀ i < L1h, (P ^ 2).coeff i < 2 ^ 36 := fun i hi => by
    simpa only [Nat.zero_mul, Nat.zero_add] using h2lt 0 (by norm_num) i hi
  have h21 : ∀ i < L1h, (P ^ 2).coeff (L1h + i) < 2 ^ 36 := fun i hi => by
    simpa only [Nat.one_mul] using h2lt 1 (by norm_num) i hi
  exact ⟨
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ h20 hlt4 (fun h => Bool.noConfusion h) h2.h0 x4 hw20 hx4 k04 hk04 s0,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ h21 hlt3 (fun h => Bool.noConfusion h) h2.h1 x3 hw21 hx3 k13 hk13 s1,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 2 (by norm_num)) hlt2 (fun h => Bool.noConfusion h) h2.h2 x2 hw22 hx2 k22 hk22 s2,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 3 (by norm_num)) hlt1 (fun h => Bool.noConfusion h) h2.h3 x1 hw23 hx1 k31 hk31 s3,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 4 (by norm_num)) hlt0 (fun h => Bool.noConfusion h) h2.h4 x0 hw24 hx0 k40 hk40 s4,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ h20 hlt5 (fun h => Bool.noConfusion h) h2.h0 x5 hw20 hx5 k05 hk05 s5,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ h21 hlt4 (fun h => Bool.noConfusion h) h2.h1 x4 hw21 hx4 k14 hk14 s6,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 2 (by norm_num)) hlt3 (fun h => Bool.noConfusion h) h2.h2 x3 hw22 hx3 k23 hk23 s7⟩

theorem computeBand1_m3B_soundP_aux (P : ℕ[X]) (h2 : S2B1H2)
    (h2lt : ∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36)
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)))
    (hw24 : h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)))
    (hw25 : h2.h5 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)))
    (hw26 : h2.h6 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)))
    (hlt0 : ∀ i < L1h, P.coeff i < 2 ^ 36)
    (hlt1 : ∀ i < L1h, P.coeff (L1h + i) < 2 ^ 36)
    (hlt2 : ∀ i < L1h, P.coeff (2 * L1h + i) < 2 ^ 36)
    (hlt3 : ∀ i < L1h, P.coeff (3 * L1h + i) < 2 ^ 36)
    (hlt4 : ∀ i < L1h, P.coeff (4 * L1h + i) < 2 ^ 36)
    (hlt5 : ∀ i < L1h, P.coeff (5 * L1h + i) < 2 ^ 36)
    (x0 x1 x2 x3 x4 x5 : ℕ)
    (hx0 : x0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : x1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : x2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : x3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : x4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : x5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (k32 k41 k50 k15 k24 k33 k42 k51 k60 : Bool × ℕ × ℕ)
    (hk32 : k32 = certPair36 400 false h2.h3 x2)
    (hk41 : k41 = certPair36 400 false h2.h4 x1)
    (hk50 : k50 = certPair36 400 false h2.h5 x0)
    (hk15 : k15 = certPair36 234 false h2.h1 x5)
    (hk24 : k24 = certPair36 234 false h2.h2 x4)
    (hk33 : k33 = certPair36 234 false h2.h3 x3)
    (hk42 : k42 = certPair36 234 false h2.h4 x2)
    (hk51 : k51 = certPair36 234 false h2.h5 x1)
    (hk60 : k60 = certPair36 234 false h2.h6 x0)
    (hok : (k32.1 && k41.1 && k50.1 && k15.1 && k24.1 && k33.1 && k42.1 && k51.1 && k60.1) = true) :
    M3BSpecP P (S2B1M3B.mk (k32.1 && k41.1 && k50.1 && k15.1 && k24.1 && k33.1 && k42.1 && k51.1 && k60.1)
      k32.2 k41.2 k50.2 k15.2 k24.2 k33.2 k42.2 k51.2 k60.2) := by
  have ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := b1_and9 hok
  have h21 : ∀ i < L1h, (P ^ 2).coeff (L1h + i) < 2 ^ 36 := fun i hi => by
    simpa only [Nat.one_mul] using h2lt 1 (by norm_num) i hi
  have hle : 234 * R ≤ L1h := by decide
  exact ⟨
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 3 (by norm_num)) hlt2 (fun h => Bool.noConfusion h) h2.h3 x2 hw23 hx2 k32 hk32 s0,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 4 (by norm_num)) hlt1 (fun h => Bool.noConfusion h) h2.h4 x1 hw24 hx1 k41 hk41 s1,
    pairSpec36_of_cert 400 L1h L1h (le_refl _) rfl (le_refl _) false _ _ (h2lt 5 (by norm_num)) hlt0 (fun h => Bool.noConfusion h) h2.h5 x0 hw25 hx0 k50 hk50 s2,
    pairSpec36_of_cert 234 (234 * R) L1h (by norm_num) rfl hle false _ _ h21 hlt5 (fun h => Bool.noConfusion h) h2.h1 x5 hw21 hx5 k15 hk15 s3,
    pairSpec36_of_cert 234 (234 * R) L1h (by norm_num) rfl hle false _ _ (h2lt 2 (by norm_num)) hlt4 (fun h => Bool.noConfusion h) h2.h2 x4 hw22 hx4 k24 hk24 s4,
    pairSpec36_of_cert 234 (234 * R) L1h (by norm_num) rfl hle false _ _ (h2lt 3 (by norm_num)) hlt3 (fun h => Bool.noConfusion h) h2.h3 x3 hw23 hx3 k33 hk33 s5,
    pairSpec36_of_cert 234 (234 * R) L1h (by norm_num) rfl hle false _ _ (h2lt 4 (by norm_num)) hlt2 (fun h => Bool.noConfusion h) h2.h4 x2 hw24 hx2 k42 hk42 s6,
    pairSpec36_of_cert 234 (234 * R) L1h (by norm_num) rfl hle false _ _ (h2lt 5 (by norm_num)) hlt1 (fun h => Bool.noConfusion h) h2.h5 x1 hw25 hx1 k51 hk51 s7,
    pairSpec36_of_cert 234 (234 * R) L1h (by norm_num) rfl hle false _ _ (h2lt 6 (by norm_num)) hlt0 (fun h => Bool.noConfusion h) h2.h6 x0 hw26 hx0 k60 hk60 s8⟩

end Band1K3A1
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_h3_5_soundP (P : ℕ[X]) (a : S2B1M3A) (b : S2B1M3B)
    (ha : M3ASpecP P a) (hb : M3BSpecP P b) (hok : (computeBand1_h3_5 a b).1 = true) :
    (∀ i < L1h, (P ^ 3).coeff (5 * L1h + i) < 2 ^ 36) ∧
    (computeBand1_h3_5 a b).2 = word (2 ^ 36) L1h (fun i => (P ^ 3).coeff (5 * L1h + i)) := by
  revert hok
  refine computeBand1_h3_5_elim a b (fun s => s.1 = true →
    (∀ i < L1h, (P ^ 3).coeff (5 * L1h + i) < 2 ^ 36) ∧
    s.2 = word (2 ^ 36) L1h (fun i => (P ^ 3).coeff (5 * L1h + i))) ?_
  intro s5a s5b s5c s5d s5e s5f s5g s5h s5i s5j hs5a hs5b hs5c hs5d hs5e hs5f hs5g hs5h hs5i hs5j hok'
  rcases ha with ⟨s04, s13, s22, s31, s40, s05, s14, s23⟩
  rcases hb with ⟨s32, s41, s50, _, _, _, _, _, _⟩
  have ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := b1_and10 hok'
  have h400 : 400 * R = L1h := rfl
  have a5a := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    (fun i hi => s04.1 (L1h + i) (by omega)) (fun i hi => s13.1 (L1h + i) (by omega)) a.k04.2 a.k13.2 s04.2.2 s13.2.2 s5a hs5a k1
  have a5b := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5a.1 (fun i hi => s22.1 (L1h + i) (by omega)) s5a.2 a.k22.2 a5a.2 s22.2.2 s5b hs5b k2
  have a5c := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5b.1 (fun i hi => s31.1 (L1h + i) (by omega)) s5b.2 a.k31.2 a5b.2 s31.2.2 s5c hs5c k3
  have a5d := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5c.1 (fun i hi => s40.1 (L1h + i) (by omega)) s5c.2 a.k40.2 a5c.2 s40.2.2 s5d hs5d k4
  have a5e := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5d.1 (fun i hi => s05.1 i (by omega)) s5d.2 a.k05.1 a5d.2 s05.2.1 s5e hs5e k5
  have a5f := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5e.1 (fun i hi => s14.1 i (by omega)) s5e.2 a.k14.1 a5e.2 s14.2.1 s5f hs5f k6
  have a5g := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5f.1 (fun i hi => s23.1 i (by omega)) s5f.2 a.k23.1 a5f.2 s23.2.1 s5g hs5g k7
  have a5h := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5g.1 (fun i hi => s32.1 i (by omega)) s5g.2 b.k32.1 a5g.2 s32.2.1 s5h hs5h k8
  have a5i := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5h.1 (fun i hi => s41.1 i (by omega)) s5h.2 b.k41.1 a5h.2 s41.2.1 s5i hs5i k9
  have a5j := k3_addW_of_cert 400 L1h L1h L1h (le_refl _) h400 (le_refl _) (le_refl _) _ _
    a5i.1 (fun i hi => s50.1 i (by omega)) s5i.2 b.k50.1 a5i.2 s50.2.1 s5j hs5j k10
  have hp3 : P ^ 3 = P ^ 2 * P := by ring
  have h5eq : ∀ i < L1h, (P ^ 3).coeff (5 * L1h + i) =
      ((((((((((conv (fun u => (P ^ 2).coeff u) (fun u => P.coeff (4 * L1h + u)) L1h L1h (L1h + i) +
                conv (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (3 * L1h + u)) L1h L1h (L1h + i)) +
               conv (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) L1h L1h (L1h + i)) +
              conv (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (L1h + u)) L1h L1h (L1h + i)) +
             conv (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff u) L1h L1h (L1h + i)) +
            conv (fun u => (P ^ 2).coeff u) (fun u => P.coeff (5 * L1h + u)) L1h L1h i) +
           conv (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (4 * L1h + u)) L1h L1h i) +
          conv (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) L1h L1h i) +
         conv (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) L1h L1h i) +
        conv (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff (L1h + u)) L1h L1h i) +
       conv (fun u => (P ^ 2).coeff (5 * L1h + u)) (fun u => P.coeff u) L1h L1h i) := by
    intro i hi; rw [hp3]
    have h := poly_mul_coeff_chunks (P ^ 2) P L1h 5 i (by decide) hi
    simp only [show (5 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, zero_mul, one_mul,
      show 5 - 0 = 5 by rfl, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl,
      show 5 - 1 - 4 = 0 by rfl] at h
    rw [h]; simp only [Nat.add_assoc]; ring
  exact ⟨fun i hi => by rw [h5eq i hi]; exact a5j.1 i hi,
         by dsimp only; rw [a5j.2]; apply word_congr; intro i hi; exact (h5eq i hi).symm⟩

theorem computeBand1_h3_6_soundP (P : ℕ[X]) (hdeg : ∀ j, 6 * L1h ≤ j → P.coeff j = 0)
    (a : S2B1M3A) (b : S2B1M3B)
    (ha : M3ASpecP P a) (hb : M3BSpecP P b) (hok : (computeBand1_h3_6 a b).1 = true) :
    (∀ i < 234 * R, (P ^ 3).coeff (6 * L1h + i) < 2 ^ 36) ∧
    (computeBand1_h3_6 a b).2 = word (2 ^ 36) (234 * R) (fun i => (P ^ 3).coeff (6 * L1h + i)) := by
  revert hok
  refine computeBand1_h3_6_elim a b (fun s => s.1 = true →
    (∀ i < 234 * R, (P ^ 3).coeff (6 * L1h + i) < 2 ^ 36) ∧
    s.2 = word (2 ^ 36) (234 * R) (fun i => (P ^ 3).coeff (6 * L1h + i))) ?_
  intro s6a s6b s6c s6d s6e s6f s6g s6h s6i s6j s6k hs6a hs6b hs6c hs6d hs6e hs6f hs6g hs6h hs6i hs6j hs6k hok'
  rcases ha with ⟨_, _, _, _, _, s05, s14, s23⟩
  rcases hb with ⟨s32, s41, s50, s15, s24, s33, s42, s51, s60⟩
  have ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := k3_and11 hok'
  have a6a := k3_addW_of_cert 234 (234 * R) L1h L1h (by norm_num) rfl (by decide) (by decide) _ _
    (fun i hi => s05.1 (L1h + i) (by omega)) (fun i hi => s14.1 (L1h + i) (by omega)) a.k05.2 a.k14.2 s05.2.2 s14.2.2 s6a hs6a k1
  have a6b := k3_addW_of_cert 234 (234 * R) (234 * R) L1h (by norm_num) rfl (le_refl _) (by decide) _ _
    a6a.1 (fun i hi => s23.1 (L1h + i) (by omega)) s6a.2 a.k23.2 a6a.2 s23.2.2 s6b hs6b k2
  have a6c := k3_addW_of_cert 234 (234 * R) (234 * R) L1h (by norm_num) rfl (le_refl _) (by decide) _ _
    a6b.1 (fun i hi => s32.1 (L1h + i) (by omega)) s6b.2 b.k32.2 a6b.2 s32.2.2 s6c hs6c k3
  have a6d := k3_addW_of_cert 234 (234 * R) (234 * R) L1h (by norm_num) rfl (le_refl _) (by decide) _ _
    a6c.1 (fun i hi => s41.1 (L1h + i) (by omega)) s6c.2 b.k41.2 a6c.2 s41.2.2 s6d hs6d k4
  have a6e := k3_addW_of_cert 234 (234 * R) (234 * R) L1h (by norm_num) rfl (le_refl _) (by decide) _ _
    a6d.1 (fun i hi => s50.1 (L1h + i) (by omega)) s6d.2 b.k50.2 a6d.2 s50.2.2 s6e hs6e k5
  have a6f := k3_addW_of_cert 234 (234 * R) (234 * R) (234 * R) (by norm_num) rfl (le_refl _) (le_refl _) _ _
    a6e.1 (fun i hi => s15.1 i (by omega)) s6e.2 b.k15.1 a6e.2 s15.2.1 s6f hs6f k6
  have a6g := k3_addW_of_cert 234 (234 * R) (234 * R) (234 * R) (by norm_num) rfl (le_refl _) (le_refl _) _ _
    a6f.1 (fun i hi => s24.1 i (by omega)) s6f.2 b.k24.1 a6f.2 s24.2.1 s6g hs6g k7
  have a6h := k3_addW_of_cert 234 (234 * R) (234 * R) (234 * R) (by norm_num) rfl (le_refl _) (le_refl _) _ _
    a6g.1 (fun i hi => s33.1 i (by omega)) s6g.2 b.k33.1 a6g.2 s33.2.1 s6h hs6h k8
  have a6i := k3_addW_of_cert 234 (234 * R) (234 * R) (234 * R) (by norm_num) rfl (le_refl _) (le_refl _) _ _
    a6h.1 (fun i hi => s42.1 i (by omega)) s6h.2 b.k42.1 a6h.2 s42.2.1 s6i hs6i k9
  have a6j := k3_addW_of_cert 234 (234 * R) (234 * R) (234 * R) (by norm_num) rfl (le_refl _) (le_refl _) _ _
    a6i.1 (fun i hi => s51.1 i (by omega)) s6i.2 b.k51.1 a6i.2 s51.2.1 s6j hs6j k10
  have a6k := k3_addW_of_cert 234 (234 * R) (234 * R) (234 * R) (by norm_num) rfl (le_refl _) (le_refl _) _ _
    a6j.1 (fun i hi => s60.1 i (by omega)) s6j.2 b.k60.1 a6j.2 s60.2.1 s6k hs6k k11
  have hp3 : P ^ 3 = P ^ 2 * P := by ring
  have h6eq : ∀ i < 234 * R, (P ^ 3).coeff (6 * L1h + i) =
      (((((((((((conv (fun u => (P ^ 2).coeff u) (fun u => P.coeff (5 * L1h + u)) L1h L1h (L1h + i) +
                 conv (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (4 * L1h + u)) L1h L1h (L1h + i)) +
                conv (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) L1h L1h (L1h + i)) +
               conv (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) L1h L1h (L1h + i)) +
              conv (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff (L1h + u)) L1h L1h (L1h + i)) +
             conv (fun u => (P ^ 2).coeff (5 * L1h + u)) (fun u => P.coeff u) L1h L1h (L1h + i)) +
            conv (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (5 * L1h + u)) (234 * R) (234 * R) i) +
           conv (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) (234 * R) (234 * R) i) +
          conv (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) (234 * R) (234 * R) i) +
         conv (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) (234 * R) (234 * R) i) +
        conv (fun u => (P ^ 2).coeff (5 * L1h + u)) (fun u => P.coeff (L1h + u)) (234 * R) (234 * R) i) +
       conv (fun u => (P ^ 2).coeff (6 * L1h + u)) (fun u => P.coeff u) (234 * R) (234 * R) i) := by
    intro i hi; rw [hp3]
    have h := poly_mul_coeff_chunks (P ^ 2) P L1h 6 i (by decide) (lt_of_lt_of_le hi (by decide))
    simp only [show (6 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, zero_mul, one_mul,
      show 6 - 0 = 6 by rfl, show 6 - 1 = 5 by rfl, show 6 - 2 = 4 by rfl, show 6 - 3 = 3 by rfl, show 6 - 4 = 2 by rfl, show 6 - 5 = 1 by rfl,
      show 6 - 1 - 5 = 0 by rfl] at h
    have hz06 : conv (fun u => (P ^ 2).coeff u) (fun u => P.coeff (6 * L1h + u)) L1h L1h i = 0 := by
      rw [b1_conv_eq_range]; refine Finset.sum_eq_zero fun u _ => ?_; split_ifs
      · rw [hdeg _ (by omega), mul_zero]
      · rfl
    rw [h, hz06,
      b1_conv_trunc_prefix _ _ L1h (234 * R) i (by decide) hi, b1_conv_trunc_prefix _ _ L1h (234 * R) i (by decide) hi,
      b1_conv_trunc_prefix _ _ L1h (234 * R) i (by decide) hi, b1_conv_trunc_prefix _ _ L1h (234 * R) i (by decide) hi,
      b1_conv_trunc_prefix _ _ L1h (234 * R) i (by decide) hi, b1_conv_trunc_prefix _ _ L1h (234 * R) i (by decide) hi]
    simp only [Nat.add_assoc]; ring
  exact ⟨fun i hi => by rw [h6eq i hi]; exact a6k.1 i hi,
         by dsimp only; rw [a6k.2]; apply word_congr; intro i hi; exact (h6eq i hi).symm⟩

end Band1K3A2
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem oddStep_le_at (sm : SplitMap) (k cNum shFinal pSh U0 : ℕ)
    (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hsh : shFinal ≤ 96) (hcNum : cNum ≤ 782936746) (hcSh : cNum ≤ 2 ^ shFinal)
    (hU0_lo : jMin ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (hcoeff : ((cNum : ℝ) / ((2 ^ shFinal : ℕ) : ℝ)) ≤ ((cK k : ℝ) / 6) * (((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)))
    (rf : ℕ → ℕ) (hrf : ∀ pos, rf pos < 2 ^ 36) (u : ℕ) (hu : u < 65536)
    (hrf_le : ∀ pos, U0 - 6 ≤ pos → pos ≤ U0 + u →
      if pos % sK k = 0 ∧ k * off ≤ pos ∧ (pos - k * off) / sK k < nK k
      then ((rf pos * 2 ^ pSh : ℕ) : ℝ) ≤ (fK sm k ((pos - k * off) / sK k) : ℝ) else rf pos = 0)
    (pW pXW W prevM : ℕ)
    (hpW : pW = word (2 ^ 96) 5 (fun i => rf (U0 - 5 + i)))
    (hpXW : pXW = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)))
    (hW : W = word (2 ^ 96) 65536 (fun u => rf (U0 + u)))
    (hprevM : prevM = (65536 * (∑ d ∈ range 6, (U0 - 1 - d) * rf (U0 - 1 - d)) -
        2049 * k * (∑ d ∈ range 6, rf (U0 - 1 - d))) / 65536) :
    ((lane 96 u (oddMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W prevM) : ℕ) : ℝ) ≤
      (cK k : ℝ) * (mainOddK sm k (U0 + u + 1) - mainOddK sm k (U0 + u)) := by
  have h6U0 : 6 ≤ U0 := le_trans (by decide) hU0_lo
  have hword := oddMainStep96_word k cNum shFinal U0 hk8 hsh hcNum h6U0 hU0_hi rf hrf pW pXW W prevM hpW hpXW hW hprevM
  dsimp only at hword
  set U := U0 + u
  set mAt : ℕ → ℕ := fun V =>
    (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d))) / 65536
  have hval_lt : ∀ v < 65536,
      (cNum * (((65536 - 2049 * k) * mAt (U0 + v) + 2049 * k * mAt (U0 + v - 1)) / 65536)) / 2 ^ shFinal < 2 ^ 96 := fun v hv =>
    (oddStep_lane_lt92 U0 cNum shFinal k rf hU0_hi hcSh hk8 hrf v hv).trans (by norm_num)
  rw [hword, lane_word 96 65536 _ hval_lt hu]
  have h1 : (((cNum * (((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1)) / 65536)) / 2 ^ shFinal : ℕ) : ℝ) ≤
      ((cNum : ℝ) / ((2 ^ shFinal : ℕ) : ℝ)) * ((1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U - 1) : ℝ)) := by
    have hf1 : (((cNum * (((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1)) / 65536)) / 2 ^ shFinal : ℕ) : ℝ) ≤
        ((cNum : ℝ) / ((2 ^ shFinal : ℕ) : ℝ)) * ((((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1)) / 65536 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (cNum * (((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1)) / 65536)) (2 ^ shFinal)
    have hf2 : ((((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1)) / 65536 : ℕ) : ℝ) ≤
        (1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U - 1) : ℝ) := by
      have hdk : 2049 * k ≤ 65536 := by omega
      have hR : ((((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1)) / 65536 : ℕ) : ℝ) * 65536 ≤
          (((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ 65536
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdk] at hR
      simp only [Nat.cast_mul] at hR; unfold deltaK eps1; linarith
    exact hf1.trans (mul_le_mul_of_nonneg_left hf2 (by positivity))
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k ≤ 1 := by unfold deltaK eps1; have : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith
  have hbl_nn : 0 ≤ (1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U - 1) : ℝ) := by
    have : 0 ≤ 1 - deltaK k := (by linarith); positivity
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hcoeff hbl_nn)
  have hU_le := oddStep_mAt_le sm k pSh U0 U hk8 hU0_lo (by omega) (by omega) rf hrf_le
  have hUm1_le := oddStep_mAt_le sm k pSh U0 (U - 1) hk8 hU0_lo (by omega) (by omega) rf (fun pos ha hb => hrf_le pos ha (by omega))
  rw [mainOddK_step_eq sm k U hk2 hk8 (by omega)]
  have hrew : ((cK k : ℝ) / 6) * (((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)) *
      ((1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U - 1) : ℝ)) =
      (cK k : ℝ) * (((1 - deltaK k) * ((mAt U : ℝ) * ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)) +
        deltaK k * ((mAt (U - 1) : ℝ) * ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ))) / 6) := by ring
  rw [hrew] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (Nat.cast_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_left hU_le (by linarith)) (mul_le_mul_of_nonneg_left hUm1_le hδ0)

end TeleStepA
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem evenStep_ge_at (sm : SplitMap) (k cNum shFinal pSh U0 : ℕ)
    (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hsh : shFinal ≤ 38) (hcNum : cNum ≤ 391468374) (hcSh : cNum ≤ 2 ^ shFinal)
    (hU0_lo : jMin ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (hcoeff : ((cK k : ℝ) / 6) * (((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)) ≤ ((cNum : ℝ) / ((2 ^ shFinal : ℕ) : ℝ)))
    (rf : ℕ → ℕ) (hrf : ∀ pos, rf pos < 2 ^ 36) (u : ℕ) (hu : u < 65536)
    (hrf_ge : ∀ pos, U0 - 5 ≤ pos → pos ≤ U0 + u + 1 →
      pos % sK k = 0 → k * off ≤ pos → (pos - k * off) / sK k < nK k →
      (fK sm k ((pos - k * off) / sK k) : ℝ) ≤ ((rf pos * 2 ^ pSh : ℕ) : ℝ))
    (pW pXW W nextM : ℕ)
    (hpW : pW = word (2 ^ 96) 5 (fun i => rf (U0 - 5 + i)))
    (hpXW : pXW = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)))
    (hW : W = word (2 ^ 96) 65536 (fun u => rf (U0 + u)))
    (hnextM : nextM = (65536 * (∑ d ∈ range 6, (U0 + 65536 - d) * rf (U0 + 65536 - d)) +
        2049 * k * (∑ d ∈ range 6, rf (U0 + 65536 - d)) + 65535) / 65536) :
    (cK k : ℝ) * (mainEvenK sm k (U0 + u + 1) - mainEvenK sm k (U0 + u)) ≤
      ((lane 96 u (evenMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W nextM) : ℕ) : ℝ) := by
  have h6U0 : 6 ≤ U0 := le_trans (by decide) hU0_lo
  have hword := evenMainStep96_word k cNum shFinal U0 hk8 hsh hcNum h6U0 hU0_hi rf hrf pW pXW W nextM hpW hpXW hW hnextM
  dsimp only at hword
  set U := U0 + u
  set mAt : ℕ → ℕ := fun V =>
    (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) / 65536
  have hval_lt : ∀ v < 65536,
      (cNum * (((65536 - 2049 * k) * mAt (U0 + v) + 2049 * k * mAt (U0 + v + 1) + 65535) / 65536) + (2 ^ shFinal - 1)) / 2 ^ shFinal < 2 ^ 96 :=
    fun v hv => (evenStep_lane_lt92 U0 cNum shFinal k rf hU0_hi hcSh hk8 hsh hrf v hv).trans (by norm_num)
  rw [hword, lane_word 96 65536 _ hval_lt hu]
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k ≤ 1 := by unfold deltaK eps1; have : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith
  have hU_ge := evenStep_mAt_ge sm k pSh U0 U hk8 hU0_lo (by omega) u (by omega) rf hrf_ge
  have hUp1_ge := evenStep_mAt_ge sm k pSh U0 (U + 1) hk8 hU0_lo (by omega) u (by omega) rf hrf_ge
  rw [mainEvenK_step_eq sm k U hk2 hk8 (by omega)]
  have hstep_le : (cK k : ℝ) * (((1 - deltaK k) * (∑ j ∈ range (nK k),
        if U - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0) +
      deltaK k * (∑ j ∈ range (nK k),
        if U - 4 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U + 1 then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0)) / 6) ≤
      ((cK k : ℝ) / 6) * (((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)) * ((1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U + 1) : ℝ)) := by
    have hrew : ((cK k : ℝ) / 6) * (((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)) *
        ((1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U + 1) : ℝ)) =
        (cK k : ℝ) * (((1 - deltaK k) * ((mAt U : ℝ) * ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ)) +
          deltaK k * ((mAt (U + 1) : ℝ) * ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ))) / 6) := by ring
    rw [show U + 1 - 5 = U - 4 by omega] at hUp1_ge
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hU_ge (by linarith)) (mul_le_mul_of_nonneg_left hUp1_ge hδ0)) (by norm_num)) (Nat.cast_nonneg _)
  have hbl_nn : 0 ≤ (1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U + 1) : ℝ) := by
    have : 0 ≤ 1 - deltaK k := (by linarith); positivity
  refine hstep_le.trans ((mul_le_mul_of_nonneg_right hcoeff hbl_nn).trans ?_)
  have hc1 : (1 - deltaK k) * (mAt U : ℝ) + deltaK k * (mAt (U + 1) : ℝ) ≤
      ((((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) / 65536 : ℕ) : ℝ) := by
    have hdk : 2049 * k ≤ 65536 := by omega
    have hm := Nat.div_add_mod ((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) 65536
    have hlt := Nat.mod_lt ((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) (by norm_num : 0 < 65536)
    have h1 : (65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) ≤
        (((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) / 65536) * 65536 := by omega
    have hR' : (65536 - 2049 * (k : ℝ)) * (mAt U : ℝ) + (2049 * (k : ℝ)) * (mAt (U + 1) : ℝ) ≤
        ((((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) / 65536 : ℕ) : ℝ) * 65536 := by
      exact_mod_cast h1
    unfold deltaK eps1; linarith
  have hc2 : ((((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) / 65536 : ℕ) : ℝ) *
      ((cNum : ℝ) / ((2 ^ shFinal : ℕ) : ℝ)) ≤
      (((cNum * (((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) / 65536) + (2 ^ shFinal - 1)) / 2 ^ shFinal : ℕ) : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    set mB := ((65536 - 2049 * k) * mAt U + 2049 * k * mAt (U + 1) + 65535) / 65536
    set D := 2 ^ shFinal
    have hposD : 0 < D := Nat.two_pow_pos shFinal
    have hm := Nat.div_add_mod (cNum * mB + (D - 1)) D
    have hlt := Nat.mod_lt (cNum * mB + (D - 1)) hposD
    have hp : cNum * mB ≤ D * ((cNum * mB + (D - 1)) / D) := by omega
    exact_mod_cast ((mul_comm mB cNum).le.trans (hp.trans_eq (mul_comm D _)))
  rw [mul_comm ((cNum : ℝ) / ((2 ^ shFinal : ℕ) : ℝ))]
  exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans hc2

end TeleStepB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA3
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem hat2Direct24_expandLor_eq (prevOdd raw12 : ℕ)
    (hprev : prevOdd < 2 ^ 12) (hraw : raw12 < 2 ^ (12 * 2 ^ 20)) :
    expandLor (mkLorMasks 48 24 19 0)
      (hat2Direct24 (HatBase.rep2T 24 19 (onesMask 12)) prevOdd raw12) =
    hat2Word 48 19 (mkHatEvenMask2T 48 19) (mkHatMasks 48 19) prevOdd
      (expand12to48 20 (masks12to48 20) raw12) := by
  let g : ℕ → ℕ := fun i => HatBase.lane 12 i raw12
  have hg : ∀ i < 2 ^ 20, g i < 2 ^ 12 := fun i _ => Nat.mod_lt _ (Nat.two_pow_pos 12)
  have h2_19 : 2 * 2 ^ 19 = 2 ^ 20 := (pow_succ' 2 19).symm
  have hg2 : ∀ i < 2 * 2 ^ 19, g i < 2 ^ 12 := fun i hi => hg i (h2_19 ▸ hi)
  have hraw_w : raw12 = HatBase.word (2 ^ 12) (2 ^ 20) g :=
    (word_lane_of_lt 12 (2 ^ 20) raw12 hraw).symm
  have hraw_w2 : raw12 = HatBase.word (2 ^ 12) (2 * 2 ^ 19) g := h2_19.symm ▸ hraw_w
  let out1 : ℕ → ℕ := fun c =>
    (if c = 0 then prevOdd else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)
  have hout1_24 : ∀ c < 2 ^ 19, out1 c < 2 ^ 24 := by
    intro c hc
    have hA : (if c = 0 then prevOdd else g (2 * c - 1)) < 2 ^ 12 := by
      cases c with
      | zero => exact hprev
      | succ c' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hg2 _ (two_mul_succ_sub_one_lt hc)
    have hB : g (2 * c) < 2 ^ 12 := hg2 (2 * c) (Nat.mul_lt_mul_of_pos_left hc two_pos)
    have hC : g (2 * c + 1) < 2 ^ 12 := hg2 (2 * c + 1) (two_mul_add_one_lt_a3 hc)
    have h4 : 4 * 2 ^ 12 ≤ 2 ^ 24 := by norm_num
    dsimp only [out1]
    calc (if c = 0 then prevOdd else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)
        < 2 ^ 12 + 2 * 2 ^ 12 + 2 ^ 12 :=
          Nat.add_lt_add (Nat.add_lt_add hA (Nat.mul_lt_mul_of_pos_left hB two_pos)) hC
      _ = 4 * 2 ^ 12 := by ring
      _ ≤ 2 ^ 24 := h4
  have hout1_48 : ∀ c < 2 ^ 19, out1 c < 2 ^ 48 := fun c hc =>
    (hout1_24 c hc).trans (by norm_num)
  have hm12 : HatBase.rep2T 24 19 (onesMask 12) = HatBase.rep (2 * 12) (2 ^ 19) (2 ^ 12 - 1) := by
    rw [onesMask_eq]
    exact HatBase.rep2T_eq_rep 19 24 (2 ^ 12 - 1) (by norm_num) (by norm_num)
  have hlhs : expandLor (mkLorMasks 48 24 19 0)
      (hat2Direct24 (HatBase.rep2T 24 19 (onesMask 12)) prevOdd raw12) =
      HatBase.word (2 ^ 48) (2 ^ 19) out1 := by
    have h1 : hat2Direct24 (HatBase.rep2T 24 19 (onesMask 12)) prevOdd raw12 =
        HatBase.word (2 ^ 24) (2 ^ 19) out1 := by
      change hat2Wide 12 (HatBase.rep2T 24 19 (onesMask 12)) prevOdd raw12 = _
      rw [hm12]
      exact hat2Wide_word 12 (2 ^ 19) (by norm_num) g prevOdd raw12 hprev hg2 hraw_w2
    rw [h1]
    exact lorExpand_word 48 24 19 (by norm_num) (by norm_num) out1 hout1_24
  have hraw48 : expand12to48 20 (masks12to48 20) raw12 = HatBase.word (2 ^ 48) (2 * 2 ^ 19) g := by
    rw [hraw_w, expand12to48_sound 20 g hg, h2_19]
  have hev48 : mkHatEvenMask2T 48 19 = HatBase.rep (2 * 48) (2 ^ 19) ((1 <<< 48) - 1) := by
    rw [mkHatEvenMask2T_eq 48 19 (by norm_num)]
    rfl
  have hms48 : mkHatMasks 48 19 = HatBase.mkMasks (2 * 48) 48 19 0 := rfl
  have hrhs := (hat2Word_word_sound 48 19 (2 ^ 19) (by norm_num) (le_refl _) g prevOdd
    (expand12to48 20 (masks12to48 20) raw12)
    (hprev.trans (by norm_num))
    (fun i hi => (hg2 i hi).trans (by norm_num))
    hout1_48 hraw48).1
  rw [hlhs, hev48, hms48]
  exact hrhs.symm

end BandFastA3
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5B
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certPairLo_spec_gen (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask w rows).maskM) (hdX : dX = dsum0 (2 ^ w) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask w rows).maskM) (hdY : dY = dsum0 (2 ^ w) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask w rows
    let m2w := repBin (Nat.shiftLeft w 1) (Nat.mul rows R) (onesMask w)
    let r := certPairLo w cm m2w isSqr X dX Y dY
    let ref := certPairRef w rows isSqr A B
    r.1 = ref.1 ∧ r.2 = ref.2.1 ∧ r.2 < 2 ^ cm.bits := by
  set cm := mkCertMask w rows
  have hXlt : X < 2 ^ cm.bits := hX ▸ land_onesMask_lt_a5 A cm.bits
  have hYlt : Y < 2 ^ cm.bits := hY ▸ land_onesMask_lt_a5 B cm.bits
  have hdX4 : dsumChunk4 w cm.m4 cm.d4 X = dX := by rw [cm_dsum4_eq_dsum0 w rows X hw hrows hXlt, hdX]
  have hdY4 : dsumChunk4 w cm.m4 cm.d4 Y = dY := by rw [cm_dsum4_eq_dsum0 w rows Y hw hrows hYlt, hdY]
  have hR : R = 32768 := by decide
  have hm2w : repBin (Nat.shiftLeft w 1) (Nat.mul rows R) (onesMask w) =
      MulCert.rep (2 * w) (rows * R) (2 ^ w - 1) := by
    rw [show Nat.shiftLeft w 1 = 2 * w by change w <<< 1 = 2 * w; rw [Nat.shiftLeft_eq]; ring, onesMask_eq]
    exact repBin_eq_rep (2 * w) (rows * R) (2 ^ w - 1) (by omega) (by
      have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w; omega) (by rw [hR]; omega)
  have hdp_eq : ∀ p : ℕ, p < 2 ^ cm.bits * 2 ^ cm.bits →
      dsumChunk2 w (repBin (Nat.shiftLeft w 1) (Nat.mul rows R) (onesMask w)) cm.d2 p =
        Nat.add (dsum0 (2 ^ w) (rows * R) (Nat.land p cm.maskM))
          (dsum0 (2 ^ w) (rows * R) (Nat.shiftRight p cm.bits)) := by
    intro p hp
    have hb : cm.bits = w * (rows * R) := rfl
    have hp2 : p < 2 ^ (2 * w * (rows * R)) := by
      rw [← pow_add, hb, show w * (rows * R) + w * (rows * R) = 2 * w * (rows * R) by ring] at hp; exact hp
    rw [hm2w, cm_d2_eq, dsumChunk2_eq_dsum0 w (rows * R) p (by omega) (cap_L2 w (rows * R) hw (by rw [hR]; omega)) hp2,
      two_mul, dsum0_split (2 ^ w) (rows * R) (rows * R) p (Nat.two_pow_pos w)]
    have hpow : (2 ^ w) ^ (rows * R) = 2 ^ cm.bits := by rw [← pow_mul, hb]
    have hlo : Nat.land p cm.maskM = p % (2 ^ w) ^ (rows * R) := by
      change p &&& onesMask cm.bits = _; rw [onesMask_eq, Nat.and_two_pow_sub_one_eq_mod, hpow]
    have hhi : Nat.shiftRight p cm.bits = p / (2 ^ w) ^ (rows * R) := by
      change p >>> cm.bits = _; rw [Nat.shiftRight_eq_div_pow, hpow]
    rw [hlo, hhi]; rfl
  cases isSqr with
  | true =>
    obtain ⟨hXY, hdXY⟩ := hSqr rfl; subst hXY; subst hdXY
    have hp_lt : Nat.pow X 2 < 2 ^ cm.bits * 2 ^ cm.bits := by
      change X ^ 2 < _; rw [sq]; exact Nat.mul_lt_mul'' hXlt hXlt
    have hlo_lt : Nat.land (Nat.pow X 2) cm.maskM < 2 ^ cm.bits := land_onesMask_lt_a5 _ cm.bits
    have hhi_lt : Nat.shiftRight (Nat.pow X 2) cm.bits < 2 ^ cm.bits := by
      change (Nat.pow X 2) >>> cm.bits < _; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul hp_lt
    unfold certPairLo certPairRef sqrCert4; simp only [↓reduceIte]
    rw [← hX, hdX4, hdp_eq (Nat.pow X 2) hp_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.land (Nat.pow X 2) cm.maskM) hw hrows hlo_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.shiftRight (Nat.pow X 2) cm.bits) hw hrows hhi_lt,
      show Nat.pow dX 2 = Nat.mul dX dX by change dX ^ 2 = dX * dX; ring]
    exact ⟨rfl, rfl, hlo_lt⟩
  | false =>
    have hp_lt : Nat.mul X Y < 2 ^ cm.bits * 2 ^ cm.bits := Nat.mul_lt_mul'' hXlt hYlt
    have hlo_lt : Nat.land (Nat.mul X Y) cm.maskM < 2 ^ cm.bits := land_onesMask_lt_a5 _ cm.bits
    have hhi_lt : Nat.shiftRight (Nat.mul X Y) cm.bits < 2 ^ cm.bits := by
      change (Nat.mul X Y) >>> cm.bits < _; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul hp_lt
    unfold certPairLo certPairRef mulCert4; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hX, ← hY, hdX4, hdY4, hdp_eq (Nat.mul X Y) hp_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.land (Nat.mul X Y) cm.maskM) hw hrows hlo_lt,
      cm_dsum4_eq_dsum0 w rows (Nat.shiftRight (Nat.mul X Y) cm.bits) hw hrows hhi_lt]
    exact ⟨rfl, rfl, hlo_lt⟩

end BandFastA5B
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certAddClean3_of_ok (w rows A B : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hA : A < 2 ^ (mkCertMask w rows).bits) (hB : B < 2 ^ (mkCertMask w rows).bits)
    (hok : (certAddClean3 (mkCertMask w rows) A B).1 = true) :
    certAddClean3 (mkCertMask w rows) A B = certAddW w rows A B ∧
    (certAddClean3 (mkCertMask w rows) A B).2 < 2 ^ (mkCertMask w rows).bits ∧
    dsum0 (2 ^ w) (rows * R) (certAddClean3 (mkCertMask w rows) A B).2 =
      dsum0 (2 ^ w) (rows * R) A + dsum0 (2 ^ w) (rows * R) B := by
  set cm := mkCertMask w rows
  set L := rows * R
  have hbits : cm.bits = w * L := rfl
  unfold certAddClean3 at hok; dsimp only at hok
  rw [Bool.and_eq_true] at hok
  have hSlt : A + B < 2 ^ cm.bits := by
    have h0 := Nat.eq_of_beq_eq_true hok.1
    change (A + B) >>> cm.bits = 0 at h0
    rw [Nat.shiftRight_eq_div_pow] at h0
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h0
  have hxor0 : ((A + B) ^^^ (A ^^^ B)) &&& MulCert.rep w L 1 = 0 := by
    have h0 := Nat.eq_of_beq_eq_true hok.2
    rwa [cm_lsbM_eq w rows hw hrows] at h0
  have hnc : ∀ k ≤ L, A % 2 ^ (w * k) + B % 2 ^ (w * k) < 2 ^ (w * k) := by
    intro k hk
    by_cases hlt : k < L
    · have htb := congrArg (fun z : ℕ => z.testBit (w * k + 0)) hxor0
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        MulCert.rep_bit w L 1 k 0 (by omega) (Nat.one_lt_two_pow (by omega)) hlt (by omega),
        Nat.add_zero, Nat.testBit_zero, show decide (1 % 2 = 1) = true from rfl, Bool.and_true,
        Nat.zero_testBit] at htb
      have hbx : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
      exact (add_testBit_xor_iff A B (w * k)).mp (hbx _ _ htb)
    · have hkL : k = L := by omega
      subst hkL
      rw [Nat.mod_eq_of_lt (hbits ▸ hA), Nat.mod_eq_of_lt (hbits ▸ hB)]
      exact hbits ▸ hSlt
  have hfa : ∀ i < L, HatBase.lane w i A < 2 ^ w := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hfb : ∀ i < L, HatBase.lane w i B < 2 ^ w := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hlane_sum : ∀ i < L, HatBase.lane w i A + HatBase.lane w i B < 2 ^ w := by
    intro i hi
    have hstep : ∀ x : ℕ, x % 2 ^ (w * (i + 1)) = x % 2 ^ (w * i) + 2 ^ (w * i) * HatBase.lane w i x := by
      intro x
      rw [HatBase.lane, Nat.shiftRight_eq_div_pow, mul_add, mul_one, pow_add]
      exact mod_mul_decomp x (2 ^ (w * i)) (2 ^ w)
    have hlt1 := hnc (i + 1) hi
    rw [hstep A, hstep B, mul_add, mul_one, pow_add] at hlt1
    have hle : 2 ^ (w * i) * (HatBase.lane w i A + HatBase.lane w i B) < 2 ^ (w * i) * 2 ^ w := by
      rw [Nat.mul_add]; omega
    exact Nat.lt_of_mul_lt_mul_left hle
  have hAw : A = MulCert.word (2 ^ w) L (fun i => HatBase.lane w i A) :=
    (word_lane_of_lt w L A (hbits ▸ hA)).symm
  have hBw : B = MulCert.word (2 ^ w) L (fun i => HatBase.lane w i B) :=
    (word_lane_of_lt w L B (hbits ▸ hB)).symm
  have hSw : A + B = MulCert.word (2 ^ w) L (fun i => HatBase.lane w i A + HatBase.lane w i B) := by
    conv_lhs => rw [hAw, hBw]
    exact MulCert.word_add (2 ^ w) L _ _
  have hdA_w : dsum0 (2 ^ w) L A = ∑ i ∈ range L, HatBase.lane w i A := by
    conv_lhs => rw [hAw]; exact dsum0_word (2 ^ w) L (Nat.two_pow_pos w) _ hfa
  have hdB_w : dsum0 (2 ^ w) L B = ∑ i ∈ range L, HatBase.lane w i B := by
    conv_lhs => rw [hBw]; exact dsum0_word (2 ^ w) L (Nat.two_pow_pos w) _ hfb
  have hdS : dsum0 (2 ^ w) L (A + B) = dsum0 (2 ^ w) L A + dsum0 (2 ^ w) L B := by
    rw [hSw, dsum0_word (2 ^ w) L (Nat.two_pow_pos w) _ hlane_sum, hdA_w, hdB_w, Finset.sum_add_distrib]
  have hcertW : certAddW w rows A B = (true, A + B) := by
    unfold certAddW; simp only []
    have hXeq : Nat.land A (onesMask (Nat.mul w (Nat.mul rows R))) = A :=
      land_onesMask_of_lt A cm.bits hA
    have hYeq : Nat.land B (onesMask (Nat.mul w (Nat.mul rows R))) = B :=
      land_onesMask_of_lt B cm.bits hB
    rw [hXeq, hYeq]
    have hdS4 : dsumChunk4 w cm.m4 cm.d4 (Nat.add A B) =
        Nat.add (dsumChunk4 w cm.m4 cm.d4 A) (dsumChunk4 w cm.m4 cm.d4 B) := by
      change dsumChunk4 w cm.m4 cm.d4 (A + B) = dsumChunk4 w cm.m4 cm.d4 A + dsumChunk4 w cm.m4 cm.d4 B
      rw [cm_dsum4_eq_dsum0 w rows _ hw hrows hSlt,
        cm_dsum4_eq_dsum0 w rows _ hw hrows hA,
        cm_dsum4_eq_dsum0 w rows _ hw hrows hB, hdS]
    have hbeqD : Nat.beq (dsumChunk4 w cm.m4 cm.d4 (Nat.add A B))
        (Nat.add (dsumChunk4 w cm.m4 cm.d4 A) (dsumChunk4 w cm.m4 cm.d4 B)) = true :=
      beq_iff_eq.mpr hdS4
    change (Nat.beq (Nat.shiftRight (Nat.add A B) cm.bits) 0 &&
      Nat.beq (dsumChunk4 w cm.m4 cm.d4 (Nat.add A B))
        (Nat.add (dsumChunk4 w cm.m4 cm.d4 A) (dsumChunk4 w cm.m4 cm.d4 B)), Nat.add A B) = _
    rw [hok.1, hbeqD]; rfl
  refine ⟨?_, hSlt, hdS⟩
  rw [hcertW]; unfold certAddClean3; dsimp only; rw [hok.1, hok.2]; rfl

end BandFastA6
end T784G4.Stage2

end
