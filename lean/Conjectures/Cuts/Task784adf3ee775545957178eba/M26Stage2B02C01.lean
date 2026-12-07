import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M20Stage2B01C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M22Stage2B01C03
import Conjectures.Cuts.Task784adf3ee775545957178eba.M23Stage2B01C04
import Conjectures.Cuts.Task784adf3ee775545957178eba.M24Stage2B01C05
import Conjectures.Cuts.Task784adf3ee775545957178eba.M25Stage2B01C06

noncomputable section

namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
theorem repBin_eq_rep (step n unit : ℕ) (hstep : 0 < step) (hunit : unit < 2 ^ step) (hn : n < 2 ^ 32) :
    repBin step n unit = MulCert.rep step n unit := by
  unfold repBin
  have hcur : unit = MulCert.word (2 ^ step) 1 (fun _ => unit) := by simp [MulCert.word]
  have hacc : 0 = MulCert.word (2 ^ step) 0 (fun _ => unit) := by simp [MulCert.word]
  have h1 := repBinAux_eq 32 n step 1 0 unit 0 unit hstep hunit hcur hacc hn
  simp only [mul_one, Nat.add_zero] at h1
  rw [h1, MulCert.rep_eq step n unit hstep]

end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem tuple_log_err (sm : SplitMap) (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (vec : Fin k → Atom B) :
    |(∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) -
      ((k * off : ℕ) + (sK k : ℝ) * (((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℝ) +
        (List.ofFn (fun i : Fin k => thetaK sm k (vec i))).sum))| ≤ deltaK k := by
  have hsum_list : (List.ofFn (fun i : Fin k => thetaK sm k (vec i))).sum =
      ∑ i : Fin k, thetaK sm k (vec i) := List.sum_ofFn
  rw [hsum_list, Nat.cast_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hmul_in : ∑ i : Fin k, ((sK k : ℝ) * (binK sm k (vec i) : ℝ) + (sK k : ℝ) * thetaK sm k (vec i)) =
      ∑ i : Fin k, (sK k : ℝ) * ((binK sm k (vec i) : ℝ) + thetaK sm k (vec i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hmul_in]
  have hoff : ((k * off : ℕ) : ℝ) = ∑ _i : Fin k, (off : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [hoff, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin k, ((M : ℝ) * Real.log (atomVal (vec i) : ℝ) -
        ((off : ℝ) + (sK k : ℝ) * ((binK sm k (vec i) : ℝ) + thetaK sm k (vec i))))|
      ≤ ∑ i : Fin k, |(M : ℝ) * Real.log (atomVal (vec i) : ℝ) -
          ((off : ℝ) + (sK k : ℝ) * ((binK sm k (vec i) : ℝ) + thetaK sm k (vec i)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, eps1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmean : (sK k : ℝ) * ((binK sm k (vec i) : ℝ) + thetaK sm k (vec i)) =
            (sm.bin (atomVal (vec i)) : ℝ) + sm.theta (atomVal (vec i)) := by
          unfold sK binK thetaK
          split_ifs
          · simp
          · simpa using mean2_exact sm (atomVal (vec i))
          · simpa using mean4_exact sm (atomVal (vec i))
        rw [hmean, abs_sub_comm]
        have hbl := sm.bin_log (atomVal (vec i)) (atomVal_ge_41 (vec i)) (atomVal_le_B (vec i))
        push_cast at hbl
        simpa [add_assoc] using hbl
    _ = deltaK k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, deltaK]

theorem thetaK_bounds (sm : SplitMap) (k : ℕ) (a : Atom B) :
    0 ≤ thetaK sm k a ∧ thetaK sm k a ≤ 1 := by
  unfold thetaK
  split_ifs
  · exact sm.theta_bounds (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a)
  · exact theta2_bounds sm (atomVal_ge_41 a) (atomVal_le_B a)
  · exact theta4_bounds sm (atomVal_ge_41 a) (atomVal_le_B a)

noncomputable def penOddK (sm : SplitMap) (k U : ℕ) : ℝ :=
  ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
    ((1 - alphaOddK k U) * wKInt sm k (mOddK k U) + alphaOddK k U * wKInt sm k (mOddK k U + 1))

noncomputable def penEvenK (sm : SplitMap) (k U : ℕ) : ℝ :=
  ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
    ((1 - alphaEvenK k U) * wKInt sm k (mEvenK k U) + alphaEvenK k U * wKInt sm k (mEvenK k U + 1))

noncomputable def R_cert_scaled (sm : SplitMap) (U : ℕ) : ℝ :=
  (cK 1 : ℝ) * mainK1 sm
  + (cK 3 : ℝ) * (mainOddK sm 3 U - penOddK sm 3 U)
  + (cK 5 : ℝ) * (mainOddK sm 5 U - penOddK sm 5 U)
  + (cK 7 : ℝ) * (mainOddK sm 7 U - penOddK sm 7 U)
  - (cK 2 : ℝ) * (mainEvenK sm 2 U + penEvenK sm 2 U + qPenEvenK sm 2 U)
  - (cK 4 : ℝ) * (mainEvenK sm 4 U + penEvenK sm 4 U + qPenEvenK sm 4 U)
  - (cK 6 : ℝ) * (mainEvenK sm 6 U + penEvenK sm 6 U + qPenEvenK sm 6 U)
  - (cK 8 : ℝ) * (mainEvenK sm 8 U + penEvenK sm 8 U + qPenEvenK sm 8 U)

theorem evenK_q_indicator_le (sm : SplitMap) (k : ℕ) (hk8 : k ≤ 8)
    (U : ℕ) (hU : jMin ≤ U) (qOff : ℕ) (hqOff : (sK k : ℝ) * (qOff : ℝ) = ((k * off : ℕ) : ℝ))
    (hspos : (0 : ℝ) < (sK k : ℝ)) (hδnn : 0 ≤ deltaK k)
    (vec : Fin k → Atom B) (ls : List ℝ) (hlen : ls.length = k)
    (hl : ∀ t ∈ ls, 0 ≤ t ∧ t ≤ 1) :
    let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
    (if ((U : ℝ) + deltaK k) / (sK k : ℝ) ≤ (((qOff : ℤ) + S : ℤ) : ℝ) ∨
        (((qOff : ℤ) + S : ℤ) : ℝ) + (ls.length : ℝ) ≤
          ((U : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ)
     then (0 : ℝ) else (ls.length : ℝ) / 4) ≤
    ((k : ℝ) / 4) *
      (∑ r ∈ range (k + 1),
        (if U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) ∧
            k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1
         then (1 : ℝ) else 0) * pbPMF ls r) := by
  intro S
  split_ifs with hdisj
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
    exact mul_nonneg (by split_ifs <;> norm_num) (pbPMF_nonneg ls hl r)
  · rw [not_or] at hdisj
    have hδ1 : deltaK k < 1 := by
      unfold deltaK eps1
      have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
      linarith
    have hS_nat : (sK k : ℝ) * (((qOff : ℤ) + S : ℤ) : ℝ) =
        ((k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) : ℕ) : ℝ) := by
      dsimp [S]
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add, hqOff, ← Nat.cast_mul, ← Nat.cast_add]
    have h1 : ((k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) : ℕ) : ℝ) < (U : ℝ) + deltaK k := by
      have := (lt_div_iff₀ hspos).mp (not_le.mp hdisj.1)
      linarith
    have h2 : (U : ℝ) + deltaK k - (L : ℝ) <
        ((k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) : ℕ) : ℝ) + (sK k : ℝ) * (k : ℝ) := by
      have := (div_lt_iff₀ hspos).mp (not_le.mp hdisj.2)
      rw [hlen] at this
      linarith
    have hall : ∀ r ∈ range (k + 1),
        (if U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) ∧
            k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1
         then (1 : ℝ) else 0) * pbPMF ls r = pbPMF ls r := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hlo : U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) := by
        have hlt_nat : U - L < k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) + sK k * k + 1 := by
          have hU_sub : ((U - L : ℕ) : ℝ) = (U : ℝ) - (L : ℝ) := by
            have : L ≤ U := by
              have hLj : L ≤ jMin := by decide
              omega
            exact Nat.cast_sub this
          have hR : ((U - L : ℕ) : ℝ) < ((k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) + sK k * k + 1 : ℕ) : ℝ) := by
            rw [hU_sub]
            push_cast at h2 ⊢
            linarith [h2, hδnn]
          exact_mod_cast hR
        have hmul_ge : sK k * (∑ i : Fin k, binK sm k (vec i)) + sK k * k ≤
            sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) := by
          rw [mul_add, mul_add]
          omega
        omega
      have hhi : k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1 := by
        have hbase : k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) ≤ U + 1 := by
          have hR : ((k * off + sK k * (∑ i : Fin k, binK sm k (vec i)) : ℕ) : ℝ) < ((U + 1 : ℕ) : ℝ) := by
            push_cast at h1 ⊢
            linarith [h1, hδ1]
          exact Nat.le_of_lt (by exact_mod_cast hR)
        have hsr : sK k * r ≤ k * sK k := by
          rw [mul_comm k (sK k)]
          exact Nat.mul_le_mul_left (sK k) hrk
        rw [mul_add]
        omega
      rw [ite_eq_left ⟨hlo, hhi⟩, one_mul]
    rw [Finset.sum_congr rfl hall, ← hlen, pbPMF_sum ls, mul_one]

theorem evenK_pointwise_bound (sm : SplitMap) (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8)
    (U : ℕ) (hU : jMin ≤ U) (qOff : ℕ) (hqOff : (sK k : ℝ) * (qOff : ℝ) = ((k * off : ℕ) : ℝ))
    (hLpos : (0 : ℝ) < (L : ℝ)) (hspos : (0 : ℝ) < (sK k : ℝ))
    (hδnn : 0 ≤ deltaK k) (h2δ : 2 * deltaK k ≤ (L : ℝ)) (hUge : (L : ℝ) ≤ (U : ℝ))
    (hα : 0 ≤ alphaEvenK k U ∧ alphaEvenK k U ≤ 1)
    (hV0 : (mEvenK k U : ℝ) + alphaEvenK k U = ((U : ℝ) - (k * off : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ))
    (vec : Fin k → Atom B) :
    (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
      ramp (U : ℝ) (L : ℝ) (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) ≤
    (∑ r ∈ range (k + 1),
      (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) + deltaK k) *
        ramp ((U : ℝ) + deltaK k) (L : ℝ)
          ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
        pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r) +
    ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
      ((1 - alphaEvenK k U) *
        (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
         let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
         if 0 ≤ mEvenK k U - S ∧ mEvenK k U - S ≤ ls.length then pbPMF ls (mEvenK k U - S).toNat else 0) +
       alphaEvenK k U *
        (let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
         let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
         if 0 ≤ mEvenK k U + 1 - S ∧ mEvenK k U + 1 - S ≤ ls.length then pbPMF ls (mEvenK k U + 1 - S).toNat else 0)) +
    ((sK k : ℝ) ^ 2 * (k : ℝ) / (4 * (L : ℝ))) *
      (∑ r ∈ range (k + 1),
        (if U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) ∧
            k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1
         then (1 : ℝ) else 0) *
        pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r) := by
  have hk1 : 1 ≤ k := by omega
  set ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
  have hlen : ls.length = k := List.length_ofFn
  have hl : ∀ t ∈ ls, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rw [List.mem_ofFn] at ht
    rcases ht with ⟨i, rfl⟩
    exact thetaK_bounds sm k (vec i)
  set S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
  set u := ∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)
  have hu0 : 0 ≤ u := by
    refine Finset.sum_nonneg fun i _ => ?_
    have ha1 : (1 : ℝ) ≤ (atomVal (vec i) : ℝ) := by
      exact_mod_cast (le_of_lt (vec i).2.1)
    exact mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg ha1)
  have hsc := scaled_ramp_even_upper (sK k : ℝ) hspos (U : ℝ) (L : ℝ) (deltaK k)
    hLpos.le hUge hδnn h2δ ls (by omega) hl
    ((qOff : ℤ) + S) u (by
      have he := tuple_log_err sm k hk1 hk8 vec
      have hmul : (sK k : ℝ) * (((qOff : ℤ) + S : ℤ) : ℝ) =
          ((k * off : ℕ) : ℝ) + (sK k : ℝ) * ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℝ) := by
        dsimp [S]
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add, hqOff]
      rw [mul_add, hmul]
      simpa [u, ls, mul_add, add_assoc] using he) hu0
    ((qOff : ℤ) + mEvenK k U) (alphaEvenK k U) hα (by
      have h1 : (qOff : ℝ) = ((k * off : ℕ) : ℝ) / (sK k : ℝ) := by
        rw [eq_div_iff hspos.ne', mul_comm, hqOff]
      rw [Int.cast_add, Int.cast_natCast, h1, add_assoc, hV0, Nat.cast_mul]
      field_simp [hspos.ne']
      ring)
  have hscL := div_le_div_of_nonneg_right hsc hLpos.le
  have hq_le := evenK_q_indicator_le sm k hk8 U hU qOff hqOff hspos hδnn vec ls hlen hl
  have hR_eq : ∀ V v : ℝ, (max 0 (V - v) - max 0 (V - (L : ℝ) - v)) / (L : ℝ) = ramp V (L : ℝ) v :=
    fun _ _ => rfl
  have hrhs_le :
      ((∑ r ∈ range (ls.length + 1),
        ((sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + r) + deltaK k) *
          (max 0 ((U : ℝ) + deltaK k - (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + r)) -
           max 0 ((U : ℝ) + deltaK k - (L : ℝ) - (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + r))) *
          pbPMF ls r) +
        (sK k : ℝ) * (U : ℝ) *
          (((((ls.length + 1) / 2 : ℕ) * (((ls.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((ls.length + 1 : ℕ) : ℝ)) *
          ((1 - alphaEvenK k U) *
            (if 0 ≤ (qOff : ℤ) + mEvenK k U - ((qOff : ℤ) + S) ∧
                (qOff : ℤ) + mEvenK k U - ((qOff : ℤ) + S) ≤ ls.length
             then pbPMF ls ((qOff : ℤ) + mEvenK k U - ((qOff : ℤ) + S)).toNat else 0) +
           alphaEvenK k U *
            (if 0 ≤ (qOff : ℤ) + mEvenK k U + 1 - ((qOff : ℤ) + S) ∧
                (qOff : ℤ) + mEvenK k U + 1 - ((qOff : ℤ) + S) ≤ ls.length
             then pbPMF ls ((qOff : ℤ) + mEvenK k U + 1 - ((qOff : ℤ) + S)).toNat else 0)) +
        (sK k : ℝ) ^ 2 *
          (if ((U : ℝ) + deltaK k) / (sK k : ℝ) ≤ (((qOff : ℤ) + S : ℤ) : ℝ) ∨
              (((qOff : ℤ) + S : ℤ) : ℝ) + (ls.length : ℝ) ≤
                ((U : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ)
           then (0 : ℝ) else (ls.length : ℝ) / 4)) / (L : ℝ) ≤
      (∑ r ∈ range (k + 1),
        (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) + deltaK k) *
          ramp ((U : ℝ) + deltaK k) (L : ℝ)
            ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
          pbPMF ls r) +
      ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
        ((1 - alphaEvenK k U) *
          (if 0 ≤ mEvenK k U - S ∧ mEvenK k U - S ≤ ls.length then pbPMF ls (mEvenK k U - S).toNat else 0) +
         alphaEvenK k U *
          (if 0 ≤ mEvenK k U + 1 - S ∧ mEvenK k U + 1 - S ≤ ls.length then pbPMF ls (mEvenK k U + 1 - S).toNat else 0)) +
      ((sK k : ℝ) ^ 2 * (k : ℝ) / (4 * (L : ℝ))) *
        (∑ r ∈ range (k + 1),
          (if U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) ∧
              k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1
           then (1 : ℝ) else 0) * pbPMF ls r) := by
    rw [add_div, add_div, Finset.sum_div, hlen]
    have hsub1 : (qOff : ℤ) + mEvenK k U - ((qOff : ℤ) + S) = mEvenK k U - S := by ring
    have hsub2 : (qOff : ℤ) + mEvenK k U + 1 - ((qOff : ℤ) + S) = mEvenK k U + 1 - S := by ring
    rw [hsub1, hsub2]
    have h1_eq : ∑ r ∈ range (k + 1),
        ((sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + (r : ℝ)) + deltaK k) *
          (max 0 ((U : ℝ) + deltaK k - (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + (r : ℝ))) -
           max 0 ((U : ℝ) + deltaK k - (L : ℝ) - (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + (r : ℝ)))) *
          pbPMF ls r / (L : ℝ) =
        ∑ r ∈ range (k + 1),
          (((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) + deltaK k) *
            ramp ((U : ℝ) + deltaK k) (L : ℝ)
              ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) *
            pbPMF ls r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcoord : (sK k : ℝ) * ((((qOff : ℤ) + S : ℤ) : ℝ) + (r : ℝ)) =
          ((k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) : ℕ) : ℝ) := by
        dsimp [S]
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add, mul_add, hqOff]
        push_cast
        ring
      rw [hcoord, ← hR_eq]; ring
    have h2_eq : (sK k : ℝ) * (U : ℝ) *
        (((((k + 1) / 2 : ℕ) * (((k + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        ((1 - alphaEvenK k U) *
          (if 0 ≤ mEvenK k U - S ∧ mEvenK k U - S ≤ k then pbPMF ls (mEvenK k U - S).toNat else 0) +
         alphaEvenK k U *
          (if 0 ≤ mEvenK k U + 1 - S ∧ mEvenK k U + 1 - S ≤ k then pbPMF ls (mEvenK k U + 1 - S).toNat else 0)) / (L : ℝ) =
        ((sK k : ℝ) * (U : ℝ) / (L : ℝ)) * cDM k *
          ((1 - alphaEvenK k U) *
            (if 0 ≤ mEvenK k U - S ∧ mEvenK k U - S ≤ k then pbPMF ls (mEvenK k U - S).toNat else 0) +
           alphaEvenK k U *
            (if 0 ≤ mEvenK k U + 1 - S ∧ mEvenK k U + 1 - S ≤ k then pbPMF ls (mEvenK k U + 1 - S).toNat else 0)) := by
      unfold cDM; ring
    have h3_le : (sK k : ℝ) ^ 2 *
        (if ((U : ℝ) + deltaK k) / (sK k : ℝ) ≤ (((qOff : ℤ) + S : ℤ) : ℝ) ∨
            (((qOff : ℤ) + S : ℤ) : ℝ) + (k : ℝ) ≤
              ((U : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ)
         then (0 : ℝ) else (k : ℝ) / 4) / (L : ℝ) ≤
        ((sK k : ℝ) ^ 2 * (k : ℝ) / (4 * (L : ℝ))) *
          (∑ r ∈ range (k + 1),
            (if U - L ≤ k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r + k) ∧
                k * off + sK k * ((∑ i : Fin k, binK sm k (vec i)) + r) ≤ U + k * sK k + 1
             then (1 : ℝ) else 0) * pbPMF ls r) := by
      have hq' := mul_le_mul_of_nonneg_left hq_le (sq_nonneg (sK k : ℝ))
      have hq'' := div_le_div_of_nonneg_right hq' hLpos.le
      rw [hlen] at hq''
      calc
        _ ≤ _ := hq''
        _ = _ := by ring
    rw [h1_eq, h2_eq]
    linarith
  have hlhs : u * ramp (U : ℝ) (L : ℝ) u =
      (u * (max 0 ((U : ℝ) - u) - max 0 ((U : ℝ) - (L : ℝ) - u))) / (L : ℝ) := by
    rw [← hR_eq]; ring
  rw [hlhs]
  exact hscL.trans hrhs_le

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem certPair36_sound (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool)
    (Na Nb : ℕ) (hNa : rows * R ≤ Na) (hNb : rows * R ≤ Nb)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ i < Na, fa i < 2 ^ 36) (hfb : ∀ i < Nb, fb i < 2 ^ 36)
    (hEq : isSqr = true → fa = fb)
    (A B : ℕ) (hA : A = word (2 ^ 36) Na fa) (hB : B = word (2 ^ 36) Nb fb)
    (hok : (certPair36 rows isSqr A B).1 = true) :
    let L := rows * R
    (∀ j < 2 * L, conv fa fb L L j < 2 ^ 36) ∧
    (certPair36 rows isSqr A B).2.1 = word (2 ^ 36) L (fun j => conv fa fb L L j) ∧
    (certPair36 rows isSqr A B).2.2 = word (2 ^ 36) L (fun j => conv fa fb L L (L + j)) := by
  set L := rows * R
  set L4 := L / 4
  have hR : R = 4 * 8192 := by decide
  have h4L4 : 4 * L4 = L := by dsimp [L4, L]; rw [hR]; omega
  have hL4_le : L4 ≤ 400 * 8192 := by dsimp [L4, L]; rw [hR]; omega
  have hL4_cap : L4 * L4 * 2 ^ 36 < 2 ^ 144 - 1 := by
    calc L4 * L4 * 2 ^ 36 ≤ (400 * 8192) * (400 * 8192) * 2 ^ 36 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL4_le hL4_le)
      _ < 2 ^ 144 - 1 := by norm_num
  have hL4_sh : Nat.shiftRight (Nat.mul rows R) 2 = L4 := by
    change (rows * R) >>> 2 = L / 4
    rw [Nat.shiftRight_eq_div_pow]
  have hm4 : repBin 144 L4 (Nat.sub (Nat.shiftLeft 1 36) 1) = rep 144 L4 ((1 <<< 36) - 1) :=
    repBin_eq_rep 144 L4 ((1 <<< 36) - 1) (by norm_num) (by norm_num) (by omega)
  have hbits : Nat.mul 36 (Nat.mul rows R) = 144 * L4 := by
    change 36 * L = 144 * L4; omega
  have hmask : onesMask (144 * L4) = (1 <<< (144 * L4)) - 1 := rfl
  have hX : Nat.land A (onesMask (Nat.mul 36 (Nat.mul rows R))) =
      word (2 ^ 36) (4 * L4) fa := by
    rw [hA, h4L4]; exact land_word_trunc 36 Na L hNa fa hfa
  have hY : Nat.land B (onesMask (Nat.mul 36 (Nat.mul rows R))) =
      word (2 ^ 36) (4 * L4) fb := by
    rw [hB, h4L4]; exact land_word_trunc 36 Nb L hNb fb hfb
  rw [hbits, hmask] at hX hY
  unfold certPair36 at hok ⊢
  extract_lets lanes L4' bits maskM m4 d4 X dX rT Y dY rF at hok ⊢
  have hL4' : L4' = L4 := hL4_sh
  have hbits' : bits = 144 * L4 := hbits
  have hmaskM' : maskM = (1 <<< (144 * L4)) - 1 := by dsimp only [maskM]; rw [hbits', hmask]
  have hm4' : m4 = rep 144 L4 ((1 <<< 36) - 1) := by dsimp only [m4]; rw [hL4', hm4]
  have hd4' : d4 = 2 ^ 144 - 1 := by dsimp only [d4]; change (1 <<< 144) - 1 = _; rw [Nat.one_shiftLeft]
  have hX' : X = word (2 ^ 36) (4 * L4) fa := by dsimp only [X]; rw [hmaskM']; exact hX
  have hlanes' : lanes = L := rfl
  cases isSqr with
  | true =>
    have hfab := hEq rfl
    subst hfab
    simp only [↓reduceIte] at hok ⊢
    have hrT : rT = sqrCert36 (144 * L4) ((1 <<< (144 * L4)) - 1) (rep 144 L4 ((1 <<< 36) - 1)) (2 ^ 144 - 1)
        (word (2 ^ 36) (4 * L4) fa) (dsumChunk144 (rep 144 L4 ((1 <<< 36) - 1)) (2 ^ 144 - 1) (word (2 ^ 36) (4 * L4) fa)) := by
      dsimp only [rT, dX]; rw [hbits', hmaskM', hm4', hd4', hX']
    rw [hrT] at hok ⊢
    rw [hlanes']
    have hs := sqrCert36_sound L4 hL4_cap fa (fun k hk => hfa k (by omega))
      _ _ rfl rfl hok
    dsimp only at hs
    rcases hs with ⟨hlt, _, hlo, _, hhi, _⟩
    refine ⟨by simpa [h4L4, show 8 * L4 = 2 * L by omega] using hlt, ?_, ?_⟩
    · simpa [h4L4] using hlo
    · simpa [h4L4] using hhi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hY' : Y = word (2 ^ 36) (4 * L4) fb := by dsimp only [Y]; rw [hmaskM']; exact hY
    have hrF : rF = mulCert36 (144 * L4) ((1 <<< (144 * L4)) - 1) (rep 144 L4 ((1 <<< 36) - 1)) (2 ^ 144 - 1)
        (word (2 ^ 36) (4 * L4) fa) (dsumChunk144 (rep 144 L4 ((1 <<< 36) - 1)) (2 ^ 144 - 1) (word (2 ^ 36) (4 * L4) fa))
        (word (2 ^ 36) (4 * L4) fb) (dsumChunk144 (rep 144 L4 ((1 <<< 36) - 1)) (2 ^ 144 - 1) (word (2 ^ 36) (4 * L4) fb)) := by
      dsimp only [rF, dX, dY]; rw [hbits', hmaskM', hm4', hd4', hX', hY']
    rw [hrF] at hok ⊢
    rw [hlanes']
    have hs := mulCert36_sound L4 hL4_cap fa fb
      (fun k hk => hfa k (by omega)) (fun k hk => hfb k (by omega))
      _ _ _ _ rfl rfl rfl rfl hok
    dsimp only at hs
    rcases hs with ⟨hlt, _, hlo, _, hhi, _⟩
    refine ⟨by simpa [h4L4, show 8 * L4 = 2 * L by omega] using hlt, ?_, ?_⟩
    · simpa [h4L4] using hlo
    · simpa [h4L4] using hhi

theorem certPair48_sound (rows : ℕ) (hrows : rows ≤ 316) (isSqr : Bool)
    (Na Nb : ℕ) (hNa : rows * R ≤ Na) (hNb : rows * R ≤ Nb)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ i < Na, fa i < 2 ^ 48) (hfb : ∀ i < Nb, fb i < 2 ^ 48)
    (hEq : isSqr = true → fa = fb)
    (A B : ℕ) (hA : A = word (2 ^ 48) Na fa) (hB : B = word (2 ^ 48) Nb fb)
    (hok : (certPair48 rows isSqr A B).1 = true) :
    let L := rows * R
    (∀ j < 2 * L, conv fa fb L L j < 2 ^ 48) ∧
    (certPair48 rows isSqr A B).2.1 = word (2 ^ 48) L (fun j => conv fa fb L L j) ∧
    (certPair48 rows isSqr A B).2.2 = word (2 ^ 48) L (fun j => conv fa fb L L (L + j)) := by
  set L := rows * R
  set L4 := L / 4
  have hR : R = 4 * 8192 := by decide
  have h4L4 : 4 * L4 = L := by dsimp [L4, L]; rw [hR]; omega
  have hL4_le : L4 ≤ 316 * 8192 := by dsimp [L4, L]; rw [hR]; omega
  have hL4_cap : L4 * L4 * 2 ^ 48 < 2 ^ 192 - 1 := by
    calc L4 * L4 * 2 ^ 48 ≤ (316 * 8192) * (316 * 8192) * 2 ^ 48 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL4_le hL4_le)
      _ < 2 ^ 192 - 1 := by norm_num
  have hL4_sh : Nat.shiftRight (Nat.mul rows R) 2 = L4 := by
    change (rows * R) >>> 2 = L / 4; rw [Nat.shiftRight_eq_div_pow]
  have hm4 : repBin 192 L4 (Nat.sub (Nat.shiftLeft 1 48) 1) = rep 192 L4 ((1 <<< 48) - 1) :=
    repBin_eq_rep 192 L4 ((1 <<< 48) - 1) (by norm_num) (by norm_num) (by omega)
  have hbits : Nat.mul 48 (Nat.mul rows R) = 192 * L4 := by change 48 * L = 192 * L4; omega
  have hmask : onesMask (192 * L4) = (1 <<< (192 * L4)) - 1 := rfl
  have hX : Nat.land A (onesMask (Nat.mul 48 (Nat.mul rows R))) =
      word (2 ^ 48) (4 * L4) fa := by rw [hA, h4L4]; exact land_word_trunc 48 Na L hNa fa hfa
  have hY : Nat.land B (onesMask (Nat.mul 48 (Nat.mul rows R))) =
      word (2 ^ 48) (4 * L4) fb := by rw [hB, h4L4]; exact land_word_trunc 48 Nb L hNb fb hfb
  rw [hbits, hmask] at hX hY
  unfold certPair48 at hok ⊢
  extract_lets lanes L4' bits maskM m4 d4 X dX rT Y dY rF at hok ⊢
  have hL4' : L4' = L4 := hL4_sh
  have hbits' : bits = 192 * L4 := hbits
  have hmaskM' : maskM = (1 <<< (192 * L4)) - 1 := by dsimp only [maskM]; rw [hbits', hmask]
  have hm4' : m4 = T784G4.Stage2.HatCoarsen.HatBase.rep 192 L4 ((1 <<< 48) - 1) := by
    dsimp only [m4]; rw [hL4', hm4, mc_rep_eq_hc]
  have hd4' : d4 = 2 ^ 192 - 1 := by dsimp only [d4]; change (1 <<< 192) - 1 = _; rw [Nat.one_shiftLeft]
  have hX' : X = T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fa := by
    dsimp only [X]; rw [hmaskM', hX, mc_word_eq_hc]
  have hlanes' : lanes = L := rfl
  cases isSqr with
  | true =>
    have hfab := hEq rfl; subst hfab
    simp only [↓reduceIte] at hok ⊢
    have hrT : rT = T784G4.Stage2.HatCoarsen.sqrCert48 (192 * L4) ((1 <<< (192 * L4)) - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.rep 192 L4 ((1 <<< 48) - 1)) (2 ^ 192 - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fa)
        (T784G4.Stage2.HatCoarsen.dsumChunk192 (T784G4.Stage2.HatCoarsen.HatBase.rep 192 L4 ((1 <<< 48) - 1)) (2 ^ 192 - 1)
          (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fa)) := by
      dsimp only [rT, dX]; rw [hbits', hmaskM', hm4', hd4', hX']
    rw [hrT] at hok ⊢
    rw [hlanes']
    have hs := T784G4.Stage2.HatCoarsen.sqrCert48_sound L4 hL4_cap fa (fun k hk => hfa k (by omega))
      _ _ rfl rfl hok
    dsimp only at hs
    rcases hs with ⟨hlt, _, hlo, _, hhi, _⟩
    refine ⟨by simpa [h4L4, show 8 * L4 = 2 * L by omega, mc_conv_eq_hc] using hlt, ?_, ?_⟩
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hlo
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hhi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hY' : Y = T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fb := by
      dsimp only [Y]; rw [hmaskM', hY, mc_word_eq_hc]
    have hrF : rF = T784G4.Stage2.HatCoarsen.mulCert48 (192 * L4) ((1 <<< (192 * L4)) - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.rep 192 L4 ((1 <<< 48) - 1)) (2 ^ 192 - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fa)
        (T784G4.Stage2.HatCoarsen.dsumChunk192 (T784G4.Stage2.HatCoarsen.HatBase.rep 192 L4 ((1 <<< 48) - 1)) (2 ^ 192 - 1)
          (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fa))
        (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fb)
        (T784G4.Stage2.HatCoarsen.dsumChunk192 (T784G4.Stage2.HatCoarsen.HatBase.rep 192 L4 ((1 <<< 48) - 1)) (2 ^ 192 - 1)
          (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 48) (4 * L4) fb)) := by
      dsimp only [rF, dX, dY]; rw [hbits', hmaskM', hm4', hd4', hX', hY']
    rw [hrF] at hok ⊢
    rw [hlanes']
    have hs := T784G4.Stage2.HatCoarsen.mulCert48_sound L4 hL4_cap fa fb
      (fun k hk => hfa k (by omega)) (fun k hk => hfb k (by omega))
      _ _ _ _ rfl rfl rfl rfl hok
    dsimp only at hs
    rcases hs with ⟨hlt, _, hlo, _, hhi, _⟩
    refine ⟨by simpa [h4L4, show 8 * L4 = 2 * L by omega, mc_conv_eq_hc] using hlt, ?_, ?_⟩
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hlo
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hhi

theorem certPair60_sound (rows : ℕ) (hrows : rows ≤ 135) (isSqr : Bool)
    (Na Nb : ℕ) (hNa : rows * R ≤ Na) (hNb : rows * R ≤ Nb)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ i < Na, fa i < 2 ^ 60) (hfb : ∀ i < Nb, fb i < 2 ^ 60)
    (hEq : isSqr = true → fa = fb)
    (A B : ℕ) (hA : A = word (2 ^ 60) Na fa) (hB : B = word (2 ^ 60) Nb fb)
    (hok : (certPair60 rows isSqr A B).1 = true) :
    let L := rows * R
    (∀ j < 2 * L, conv fa fb L L j < 2 ^ 60) ∧
    (certPair60 rows isSqr A B).2.1 = word (2 ^ 60) L (fun j => conv fa fb L L j) ∧
    (certPair60 rows isSqr A B).2.2 = word (2 ^ 60) L (fun j => conv fa fb L L (L + j)) := by
  set L := rows * R
  set L4 := L / 4
  have hR : R = 4 * 8192 := by decide
  have h4L4 : 4 * L4 = L := by dsimp [L4, L]; rw [hR]; omega
  have hL4_le : L4 ≤ 135 * 8192 := by dsimp [L4, L]; rw [hR]; omega
  have hL4_cap : L4 * L4 * 2 ^ 60 < 2 ^ 240 - 1 := by
    calc L4 * L4 * 2 ^ 60 ≤ (135 * 8192) * (135 * 8192) * 2 ^ 60 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL4_le hL4_le)
      _ < 2 ^ 240 - 1 := by norm_num
  have hL4_sh : Nat.shiftRight (Nat.mul rows R) 2 = L4 := by
    change (rows * R) >>> 2 = L / 4; rw [Nat.shiftRight_eq_div_pow]
  have hm4 : repBin 240 L4 (Nat.sub (Nat.shiftLeft 1 60) 1) = rep 240 L4 ((1 <<< 60) - 1) :=
    repBin_eq_rep 240 L4 ((1 <<< 60) - 1) (by norm_num) (by norm_num) (by omega)
  have hbits : Nat.mul 60 (Nat.mul rows R) = 240 * L4 := by change 60 * L = 240 * L4; omega
  have hmask : onesMask (240 * L4) = (1 <<< (240 * L4)) - 1 := rfl
  have hX : Nat.land A (onesMask (Nat.mul 60 (Nat.mul rows R))) =
      word (2 ^ 60) (4 * L4) fa := by rw [hA, h4L4]; exact land_word_trunc 60 Na L hNa fa hfa
  have hY : Nat.land B (onesMask (Nat.mul 60 (Nat.mul rows R))) =
      word (2 ^ 60) (4 * L4) fb := by rw [hB, h4L4]; exact land_word_trunc 60 Nb L hNb fb hfb
  rw [hbits, hmask] at hX hY
  unfold certPair60 at hok ⊢
  extract_lets lanes L4' bits maskM m4 d4 X dX rT Y dY rF at hok ⊢
  have hL4' : L4' = L4 := hL4_sh
  have hbits' : bits = 240 * L4 := hbits
  have hmaskM' : maskM = (1 <<< (240 * L4)) - 1 := by dsimp only [maskM]; rw [hbits', hmask]
  have hm4' : m4 = T784G4.Stage2.HatCoarsen.HatBase.rep 240 L4 ((1 <<< 60) - 1) := by
    dsimp only [m4]; rw [hL4', hm4, mc_rep_eq_hc]
  have hd4' : d4 = 2 ^ 240 - 1 := by dsimp only [d4]; change (1 <<< 240) - 1 = _; rw [Nat.one_shiftLeft]
  have hX' : X = T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fa := by
    dsimp only [X]; rw [hmaskM', hX, mc_word_eq_hc]
  have hlanes' : lanes = L := rfl
  cases isSqr with
  | true =>
    have hfab := hEq rfl; subst hfab
    simp only [↓reduceIte] at hok ⊢
    have hrT : rT = T784G4.Stage2.HatCoarsen.sqrCert60 (240 * L4) ((1 <<< (240 * L4)) - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.rep 240 L4 ((1 <<< 60) - 1)) (2 ^ 240 - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fa)
        (T784G4.Stage2.HatCoarsen.dsumChunk240 (T784G4.Stage2.HatCoarsen.HatBase.rep 240 L4 ((1 <<< 60) - 1)) (2 ^ 240 - 1)
          (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fa)) := by
      dsimp only [rT, dX]; rw [hbits', hmaskM', hm4', hd4', hX']
    rw [hrT] at hok ⊢
    rw [hlanes']
    have hs := T784G4.Stage2.HatCoarsen.sqrCert60_sound L4 hL4_cap fa (fun k hk => hfa k (by omega))
      _ _ rfl rfl hok
    dsimp only at hs
    rcases hs with ⟨hlt, _, hlo, _, hhi, _⟩
    refine ⟨by simpa [h4L4, show 8 * L4 = 2 * L by omega, mc_conv_eq_hc] using hlt, ?_, ?_⟩
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hlo
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hhi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hY' : Y = T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fb := by
      dsimp only [Y]; rw [hmaskM', hY, mc_word_eq_hc]
    have hrF : rF = T784G4.Stage2.HatCoarsen.mulCert60 (240 * L4) ((1 <<< (240 * L4)) - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.rep 240 L4 ((1 <<< 60) - 1)) (2 ^ 240 - 1)
        (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fa)
        (T784G4.Stage2.HatCoarsen.dsumChunk240 (T784G4.Stage2.HatCoarsen.HatBase.rep 240 L4 ((1 <<< 60) - 1)) (2 ^ 240 - 1)
          (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fa))
        (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fb)
        (T784G4.Stage2.HatCoarsen.dsumChunk240 (T784G4.Stage2.HatCoarsen.HatBase.rep 240 L4 ((1 <<< 60) - 1)) (2 ^ 240 - 1)
          (T784G4.Stage2.HatCoarsen.HatBase.word (2 ^ 60) (4 * L4) fb)) := by
      dsimp only [rF, dX, dY]; rw [hbits', hmaskM', hm4', hd4', hX', hY']
    rw [hrF] at hok ⊢
    rw [hlanes']
    have hs := T784G4.Stage2.HatCoarsen.mulCert60_sound L4 hL4_cap fa fb
      (fun k hk => hfa k (by omega)) (fun k hk => hfb k (by omega))
      _ _ _ _ rfl rfl rfl rfl hok
    dsimp only at hs
    rcases hs with ⟨hlt, _, hlo, _, hhi, _⟩
    refine ⟨by simpa [h4L4, show 8 * L4 = 2 * L by omega, mc_conv_eq_hc] using hlt, ?_, ?_⟩
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hlo
    · simpa [h4L4, mc_word_eq_hc, mc_conv_eq_hc, mc_rep_eq_hc] using hhi

theorem certAddW_sound (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (Na Nb : ℕ) (hNa : rows * R ≤ Na) (hNb : rows * R ≤ Nb)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ i < Na, fa i < 2 ^ w) (hfb : ∀ i < Nb, fb i < 2 ^ w)
    (A B : ℕ) (hA : A = word (2 ^ w) Na fa) (hB : B = word (2 ^ w) Nb fb)
    (hok : (certAddW w rows A B).1 = true) :
    (∀ i < rows * R, fa i + fb i < 2 ^ w) ∧
    (certAddW w rows A B).2 = word (2 ^ w) (rows * R) (fun i => fa i + fb i) := by
  set L := rows * R
  set L4 := L / 4
  have hR : R = 4 * 8192 := by decide
  have h4L4 : 4 * L4 = L := by dsimp [L4, L]; rw [hR]; omega
  have hL4_le : L4 ≤ 400 * 8192 := by dsimp [L4, L]; rw [hR]; omega
  have hL4_sh : Nat.shiftRight (Nat.mul rows R) 2 = L4 := by
    change (rows * R) >>> 2 = L / 4; rw [Nat.shiftRight_eq_div_pow]
  have hcap : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1 := by
    have h1 : L4 * L4 ≤ 2 ^ 44 := by
      calc L4 * L4 ≤ (400 * 8192) * (400 * 8192) := Nat.mul_le_mul hL4_le hL4_le
        _ ≤ 2 ^ 44 := by norm_num
    have h2 : 2 ^ (44 + w) < 2 ^ (4 * w) - 1 := by
      have : 2 ^ (44 + w) + 2 ≤ 2 ^ (4 * w) := by
        have hlt : 44 + w + 1 ≤ 4 * w := by omega
        have hp := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hlt
        rw [pow_succ] at hp
        have hpos : 2 ^ 1 ≤ 2 ^ (44 + w) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    calc L4 * L4 * 2 ^ w ≤ 2 ^ 44 * 2 ^ w := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (44 + w) := (pow_add 2 44 w).symm
      _ < 2 ^ (4 * w) - 1 := h2
  have hm4 : repBin (Nat.shiftLeft w 2) L4 (Nat.sub (Nat.shiftLeft 1 w) 1) =
      rep (4 * w) L4 ((1 <<< w) - 1) := by
    have hw4 : Nat.shiftLeft w 2 = 4 * w := by change w <<< 2 = 4 * w; rw [Nat.shiftLeft_eq]; ring
    rw [hw4]
    exact repBin_eq_rep (4 * w) L4 ((1 <<< w) - 1) (by omega) (by
      rw [Nat.one_shiftLeft]
      have : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ w := Nat.two_pow_pos w; omega) (by omega)
  have hX : Nat.land A (onesMask (Nat.mul w (Nat.mul rows R))) =
      word (2 ^ w) (4 * L4) fa := by rw [hA, h4L4]; exact land_word_trunc w Na L hNa fa hfa
  have hY : Nat.land B (onesMask (Nat.mul w (Nat.mul rows R))) =
      word (2 ^ w) (4 * L4) fb := by rw [hB, h4L4]; exact land_word_trunc w Nb L hNb fb hfb
  unfold certAddW at hok ⊢
  extract_lets lanes L4' bits maskM X Y w4 m4 d4 S hi0 okD at hok ⊢
  have hX' : X = word (2 ^ w) (4 * L4) fa := hX
  have hY' : Y = word (2 ^ w) (4 * L4) fb := hY
  have hw4' : w4 = 4 * w := by change w <<< 2 = 4 * w; rw [Nat.shiftLeft_eq]; ring
  have hm4' : m4 = rep (4 * w) L4 ((1 <<< w) - 1) := by
    dsimp only [m4]; rw [show L4' = L4 from hL4_sh, hm4]
  have hS' : S = word (2 ^ w) (4 * L4) fa + word (2 ^ w) (4 * L4) fb := by
    dsimp only [S]; change X + Y = _; rw [hX', hY']
  rw [Bool.and_eq_true] at hok
  set Xw := word (2 ^ w) (4 * L4) fa
  set Yw := word (2 ^ w) (4 * L4) fb
  have hbits_eq : Nat.mul w (Nat.mul rows R) = 4 * w * L4 := by
    change w * L = 4 * w * L4; rw [← h4L4]; ring
  have hhi : (Xw + Yw) >>> (4 * w * L4) = 0 := by
    have h0 : hi0 = true := hok.1
    dsimp only [hi0] at h0
    have h0' := Nat.eq_of_beq_eq_true h0
    change Nat.shiftRight S bits = 0 at h0'
    rw [hS'] at h0'
    dsimp only [bits, lanes] at h0'
    rw [hbits_eq] at h0'
    exact h0'
  have hdsum : dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) (Xw + Yw) =
      dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) Xw +
      dsumChunk4 w (rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) Yw := by
    have h2 : okD = true := hok.2
    dsimp only [okD] at h2
    have h2' := Nat.eq_of_beq_eq_true h2
    dsimp only [d4] at h2'
    rw [hm4', hw4', hS', hX', hY'] at h2'
    exact h2'
  have hadd := addCert4_sound w L4 (by omega) hcap fa fb
    (fun i hi => hfa i (by omega)) (fun i hi => hfb i (by omega)) Xw Yw _ _
    rfl rfl rfl rfl hhi hdsum
  refine ⟨by simpa [h4L4] using hadd.1, ?_⟩
  change S = word (2 ^ w) L (fun i => fa i + fb i)
  rw [hS', ← h4L4]; exact word_add _ _ _ _

theorem pqWordW_sound (w lanes : ℕ) (hw : 36 ≤ w) (hdiv : 4 ∣ lanes) (hcap : lanes ≤ 14000000)
    (f : ℕ → ℕ) (hf : ∀ i < lanes, f i < 2 ^ w)
    (X : ℕ) (hX : X = word (2 ^ w) lanes f) :
    (pqWordW w lanes X).1 = ∑ i ∈ range lanes, f i ∧
    (pqWordW w lanes X).2 = ∑ i ∈ range lanes, i * f i := by
  set L4 := lanes / 4
  have h4L4 : 4 * L4 = lanes := Nat.mul_div_cancel' hdiv
  have hL4_sh : Nat.shiftRight lanes 2 = L4 := by
    change lanes >>> 2 = lanes / 4; rw [Nat.shiftRight_eq_div_pow]
  have hbound : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1 := by
    have hL4_le : L4 ≤ 3500000 := by omega
    have h1 : L4 * L4 ≤ 2 ^ 48 := by
      calc L4 * L4 ≤ 3500000 * 3500000 := Nat.mul_le_mul hL4_le hL4_le
        _ ≤ 2 ^ 48 := by norm_num
    have h2 : 2 ^ (48 + w) < 2 ^ (4 * w) - 1 := by
      have : 2 ^ (48 + w) + 2 ≤ 2 ^ (4 * w) := by
        have hlt : 48 + w + 1 ≤ 4 * w := by omega
        have hp := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hlt
        rw [pow_succ] at hp
        have hpos : 2 ^ 1 ≤ 2 ^ (48 + w) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    calc L4 * L4 * 2 ^ w ≤ 2 ^ 48 * 2 ^ w := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (48 + w) := (pow_add 2 48 w).symm
      _ < 2 ^ (4 * w) - 1 := h2
  have hw4 : Nat.shiftLeft w 2 = 4 * w := by change w <<< 2 = 4 * w; rw [Nat.shiftLeft_eq]; ring
  have hm4 : repBin (Nat.shiftLeft w 2) L4 (Nat.sub (Nat.shiftLeft 1 w) 1) =
      rep (4 * w) L4 ((1 <<< w) - 1) := by
    rw [hw4]
    exact repBin_eq_rep (4 * w) L4 ((1 <<< w) - 1) (by omega) (by
      rw [Nat.one_shiftLeft]
      have : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ w := Nat.two_pow_pos w; omega) (by omega)
  unfold pqWordW
  dsimp only
  rw [hL4_sh, hm4, hw4]
  have hs := pqChunk4_sound w L4 (by omega) hbound f (by simpa [h4L4] using hf)
    X (by simpa [h4L4] using hX)
  rw [h4L4] at hs
  rw [show Nat.sub (Nat.shiftLeft 1 (4 * w)) 1 = (1 <<< (4 * w)) - 1 from rfl, hs]
  exact ⟨rfl, rfl⟩

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
noncomputable def penTotalScaled (sm : SplitMap) (U : ℕ) : ℝ :=
  (cK 3 : ℝ) * penOddK sm 3 U
  + (cK 5 : ℝ) * penOddK sm 5 U
  + (cK 7 : ℝ) * penOddK sm 7 U
  + (cK 2 : ℝ) * (penEvenK sm 2 U + qPenEvenK sm 2 U)
  + (cK 4 : ℝ) * (penEvenK sm 4 U + qPenEvenK sm 4 U)
  + (cK 6 : ℝ) * (penEvenK sm 6 U + qPenEvenK sm 6 U)
  + (cK 8 : ℝ) * (penEvenK sm 8 U + qPenEvenK sm 8 U)

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem penOdd_dom (sm : SplitMap) (k shPen slack s w pSh idxBase win U : ℕ) (cs : List ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hsK : sK k = s)
    (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hU_lo : jMin ≤ U) (_hU_hi : U ≤ jMax)
    (hsh : shK k = pSh + shPen) (hlen : cs.length = 2 * s)
    (hslack_c : slack = 0 ∨ (cK k : ℝ) * ((s : ℝ) / 6) * cDM k ≤ (slack : ℝ))
    (hcoeff : ∀ t < s,
      (cK k : ℝ) * ((s : ℝ) / 6) * cDM k * (((t : ℝ) + deltaK k) / (s : ℝ)) ≤ (cs.getD (2 * s - 1 - t) 0 : ℝ) ∧
      (cK k : ℝ) * ((s : ℝ) / 6) * cDM k * ((((s - t : ℕ) : ℝ) - deltaK k) / (s : ℝ)) ≤ (cs.getD (s - 1 - t) 0 : ℝ))
    (hf_hi : ∀ m : ℕ, U - s ≤ k * off + s * m → k * off + s * m ≤ U + s - 1 →
      fK sm k m ≤ (readFineAt s w idxBase (k * off + s * m) win + (if slack = 0 then 0 else 1)) * 2 ^ pSh) :
    let dmW := scalarWDown s w idxBase (U + (s - 1)) win cs
    (cK k : ℝ) * penOddK sm k U ≤
      (((U * (dmW + slack) + (2 ^ shPen - 1)) / 2 ^ shPen : ℕ) : ℝ) := by
  intro dmW
  have hs_pos : 0 < s := by rcases hs with rfl | rfl | rfl <;> omega
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have h2sh_pos : (0 : ℝ) < ((2 ^ shPen : ℕ) : ℝ) := by positivity
  have h2p_pos : (0 : ℝ) < ((2 ^ pSh : ℕ) : ℝ) := by positivity
  have hU_ge8 : 8 ≤ U := by have : 8 ≤ jMin := (by decide); omega
  have hceil : (((U * (dmW + slack) : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) ≤
      (((U * (dmW + slack) + (2 ^ shPen - 1)) / 2 ^ shPen : ℕ) : ℝ) := by
    rw [div_le_iff₀ h2sh_pos]
    have hpos := Nat.two_pow_pos shPen
    have hmod := Nat.div_add_mod (U * (dmW + slack) + (2 ^ shPen - 1)) (2 ^ shPen)
    have hlt := Nat.mod_lt (U * (dmW + slack) + (2 ^ shPen - 1)) hpos
    rw [mul_comm] at hmod
    exact_mod_cast (by omega : U * (dmW + slack) ≤
      ((U * (dmW + slack) + (2 ^ shPen - 1)) / 2 ^ shPen) * 2 ^ shPen)
  refine le_trans ?_ hceil
  have hα0 : 0 ≤ alphaOddK k U := by
    unfold alphaOddK mOddK; linarith [Int.floor_le (((U : ℝ) - (k * off : ℝ) - deltaK k) / (sK k : ℝ))]
  have hα1 : alphaOddK k U ≤ 1 := by
    unfold alphaOddK mOddK; linarith [Int.lt_floor_add_one (((U : ℝ) - (k * off : ℝ) - deltaK k) / (sK k : ℝ))]
  have hm_bounds := penOdd_hm_bounds k s U hs_pos hsK hk2 hk8
  set m := mOddK k U
  set tZ : ℤ := (k * off : ℤ) + (s : ℤ) * m - ((U : ℤ) - (s : ℤ))
  have htZ_lo : 0 ≤ tZ := by dsimp [tZ]; omega
  have htZ_hi : tZ < (s : ℤ) := by dsimp [tZ]; omega
  set t := tZ.toNat
  have ht_cast : (t : ℤ) = tZ := Int.toNat_of_nonneg htZ_lo
  have ht_lt : t < s := by omega
  have hα_eq : alphaOddK k U = (((s - t : ℕ) : ℝ) - deltaK k) / (s : ℝ) := by
    unfold alphaOddK; rw [hsK]
    have hdiff : (U : ℝ) - (k * off : ℝ) - (s : ℝ) * (m : ℝ) = ((s - t : ℕ) : ℝ) := by
      have hz : (U : ℤ) - (k * off : ℤ) - (s : ℤ) * m = ((s - t : ℕ) : ℤ) := by
        rw [Nat.cast_sub ht_lt.le]; omega
      have hR : (((U : ℤ) - (k * off : ℤ) - (s : ℤ) * m : ℤ) : ℝ) = (((s - t : ℕ) : ℤ) : ℝ) :=
        congrArg Int.cast hz
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hR
    field_simp [hsR.ne']; linarith
  have h1α_eq : 1 - alphaOddK k U = ((t : ℝ) + deltaK k) / (s : ℝ) := by
    rw [hα_eq, Nat.cast_sub ht_lt.le]; field_simp [hsR.ne']; ring
  set C : ℝ := (cK k : ℝ) * ((s : ℝ) / 6) * cDM k
  have hC_nn : 0 ≤ C := by dsimp [C]; unfold cK cDM; positivity
  set dL := 2 * s - 1 - t
  set dR := s - 1 - t
  have hcLR := hcoeff t ht_lt
  have hC_L : C * (1 - alphaOddK k U) ≤ (cs.getD dL 0 : ℝ) := by rw [h1α_eq]; exact hcLR.1
  have hC_R : C * alphaOddK k U ≤ (cs.getD dR 0 : ℝ) := by rw [hα_eq]; exact hcLR.2
  set e : ℕ := if slack = 0 then 0 else 1
  have hCe_le : C * (e : ℝ) ≤ (slack : ℝ) := by
    rcases hslack_c with rfl | hle
    · simp [e]
    · by_cases hs0 : slack = 0
      · simp [e, hs0]
      · simp only [e, hs0, ↓reduceIte, Nat.cast_one, mul_one]; exact hle
  have htermL : wKInt sm k m ≤
      (((readFineAt s w idxBase (U + (s - 1) - dL) win + e : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) := by
    unfold wKInt; split_ifs with hm0
    · unfold wK
      have hpos : k * off + s * m.toNat = U + (s - 1) - dL := by
        have hpZ : ((k * off + s * m.toNat : ℕ) : ℤ) = (k * off : ℤ) + (s : ℤ) * m := by
          push_cast; rw [Int.toNat_of_nonneg hm0]
        omega
      have hf := hf_hi m.toNat (by omega) (by omega)
      rw [hpos] at hf
      rw [hsh, pow_add, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right h2sh_pos, div_le_iff₀ h2p_pos]
      exact_mod_cast hf
    · positivity
  have htermR : wKInt sm k (m + 1) ≤
      (((readFineAt s w idxBase (U + (s - 1) - dR) win + e : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) := by
    unfold wKInt; split_ifs with hm1
    · unfold wK
      have hpos : k * off + s * (m + 1).toNat = U + (s - 1) - dR := by
        have hpZ : ((k * off + s * (m + 1).toNat : ℕ) : ℤ) = (k * off : ℤ) + (s : ℤ) * (m + 1) := by
          push_cast; rw [Int.toNat_of_nonneg hm1]
        have : (s : ℤ) * (m + 1) = (s : ℤ) * m + (s : ℤ) := by ring
        omega
      have hf := hf_hi (m + 1).toNat (by omega) (by omega)
      rw [hpos] at hf
      rw [hsh, pow_add, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right h2sh_pos, div_le_iff₀ h2p_pos]
      exact_mod_cast hf
    · positivity
  have hpair := sum_two_weighted_le_scalarWDown s w idxBase (U + (s - 1)) win cs dL dR
    (by omega) (by omega) (by omega)
  have hcomb : C * ((1 - alphaOddK k U) * wKInt sm k m + alphaOddK k U * wKInt sm k (m + 1)) ≤
      (((dmW + slack : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left htermL (mul_nonneg hC_nn (by linarith : 0 ≤ 1 - alphaOddK k U))
    have h2 := mul_le_mul_of_nonneg_left htermR (mul_nonneg hC_nn hα0)
    have h3 : (C * (1 - alphaOddK k U)) * (readFineAt s w idxBase (U + (s - 1) - dL) win : ℝ) ≤
        (cs.getD dL 0 : ℝ) * (readFineAt s w idxBase (U + (s - 1) - dL) win : ℝ) :=
      mul_le_mul_of_nonneg_right hC_L (Nat.cast_nonneg _)
    have h4 : (C * alphaOddK k U) * (readFineAt s w idxBase (U + (s - 1) - dR) win : ℝ) ≤
        (cs.getD dR 0 : ℝ) * (readFineAt s w idxBase (U + (s - 1) - dR) win : ℝ) :=
      mul_le_mul_of_nonneg_right hC_R (Nat.cast_nonneg _)
    have hpairR : (cs.getD dL 0 : ℝ) * (readFineAt s w idxBase (U + (s - 1) - dL) win : ℝ) +
        (cs.getD dR 0 : ℝ) * (readFineAt s w idxBase (U + (s - 1) - dR) win : ℝ) ≤ (dmW : ℝ) := by
      exact_mod_cast hpair
    have hnum : (C * (1 - alphaOddK k U)) * ((readFineAt s w idxBase (U + (s - 1) - dL) win : ℝ) + (e : ℝ)) +
        (C * alphaOddK k U) * ((readFineAt s w idxBase (U + (s - 1) - dR) win : ℝ) + (e : ℝ)) ≤
        (dmW : ℝ) + (slack : ℝ) := by
      have hid : (C * (1 - alphaOddK k U)) * (e : ℝ) + (C * alphaOddK k U) * (e : ℝ) = C * (e : ℝ) := by ring
      linarith
    have hdiv : ((C * (1 - alphaOddK k U)) * ((readFineAt s w idxBase (U + (s - 1) - dL) win : ℝ) + (e : ℝ)) +
        (C * alphaOddK k U) * ((readFineAt s w idxBase (U + (s - 1) - dR) win : ℝ) + (e : ℝ))) / ((2 ^ shPen : ℕ) : ℝ) ≤
        ((dmW : ℝ) + (slack : ℝ)) / ((2 ^ shPen : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hnum h2sh_pos.le
    rw [Nat.cast_add] at h1 h2 ⊢
    calc C * ((1 - alphaOddK k U) * wKInt sm k m + alphaOddK k U * wKInt sm k (m + 1))
        = (C * (1 - alphaOddK k U)) * wKInt sm k m + (C * alphaOddK k U) * wKInt sm k (m + 1) := by ring
      _ ≤ _ + _ := add_le_add h1 h2
      _ = ((C * (1 - alphaOddK k U)) * ((readFineAt s w idxBase (U + (s - 1) - dL) win : ℝ) + (e : ℝ)) +
            (C * alphaOddK k U) * ((readFineAt s w idxBase (U + (s - 1) - dR) win : ℝ) + (e : ℝ))) /
            ((2 ^ shPen : ℕ) : ℝ) := by ring
      _ ≤ ((dmW : ℝ) + (slack : ℝ)) / ((2 ^ shPen : ℕ) : ℝ) := hdiv
  have hpen_le : (cK k : ℝ) * penOddK sm k U ≤
      (U : ℝ) * (((dmW + slack : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) := by
    unfold penOddK L; rw [hsK]
    have hmul := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg U)
    calc (cK k : ℝ) * ((s : ℝ) * (U : ℝ) / 6 * cDM k *
            ((1 - alphaOddK k U) * wKInt sm k m + alphaOddK k U * wKInt sm k (m + 1)))
        = (U : ℝ) * (C * ((1 - alphaOddK k U) * wKInt sm k m + alphaOddK k U * wKInt sm k (m + 1))) := by
            dsimp [C]; ring
      _ ≤ _ := hmul
  refine hpen_le.trans (le_of_eq ?_)
  push_cast; ring

theorem penEven_qsum_le (sm : SplitMap) (k shPen s w pSh idxBase win U : ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hsK : sK k = s)
    (hk8 : k ≤ 8) (hU_ge48 : 48 ≤ U) (hsh : shK k = pSh + shPen)
    (hf_hi : ∀ m : ℕ, U - 47 ≤ k * off + s * m → k * off + s * m ≤ U + 36 →
      fK sm k m ≤ readFineAt s w idxBase (k * off + s * m) win * 2 ^ pSh) :
    (∑ j ∈ range (nK k),
      if U - L ≤ k * off + sK k * (j + k) ∧ k * off + sK k * j ≤ U + k * sK k + 1 then wK sm k j else 0) ≤
    ((scalarSumLen s w idxBase 48 (U + 36) win + scalarSumLen s w idxBase 48 U win : ℕ) : ℝ) /
      ((2 ^ shPen : ℕ) : ℝ) := by
  have hs_pos : 0 < s := by rcases hs with rfl | rfl | rfl <;> omega
  have h2sh_pos : (0 : ℝ) < ((2 ^ shPen : ℕ) : ℝ) := by positivity
  have h2p_pos : (0 : ℝ) < ((2 ^ pSh : ℕ) : ℝ) := by positivity
  have hks : k * s ≤ 32 := by rcases hs with rfl | rfl | rfl <;> omega
  have hL6 : L = 6 := rfl
  have hsum_nat : (∑ j ∈ range (nK k),
        if U - L ≤ k * off + s * (j + k) ∧ k * off + s * j ≤ U + k * s + 1
        then readFineAt s w idxBase (k * off + s * j) win else 0) ≤
      scalarSumLen s w idxBase 48 (U + 36) win + scalarSumLen s w idxBase 48 U win := by
    have hsplit : ∀ j ∈ range (nK k),
        (if U - L ≤ k * off + s * (j + k) ∧ k * off + s * j ≤ U + k * s + 1
          then readFineAt s w idxBase (k * off + s * j) win else 0) ≤
        (if U - 47 ≤ k * off + s * j ∧ k * off + s * j ≤ U
          then readFineAt s w idxBase (k * off + s * j) win else 0) +
        (if U + 1 ≤ k * off + s * j ∧ k * off + s * j ≤ U + 36
          then readFineAt s w idxBase (k * off + s * j) win else 0) := by
      intro j _
      have hmul : s * (j + k) = s * j + k * s := by ring
      split_ifs <;> omega
    have hsub1 := sum_filter_le_scalarSumLen k s w idxBase win U (U - 47) U hs_pos (by omega) (le_refl _)
    have hsub2 := sum_filter_le_scalarSumLen k s w idxBase win (U + 36) (U + 1) (U + 36) hs_pos (by omega) (le_refl _)
    calc _ ≤ ∑ j ∈ range (nK k),
            ((if U - 47 ≤ k * off + s * j ∧ k * off + s * j ≤ U
              then readFineAt s w idxBase (k * off + s * j) win else 0) +
             (if U + 1 ≤ k * off + s * j ∧ k * off + s * j ≤ U + 36
              then readFineAt s w idxBase (k * off + s * j) win else 0)) := Finset.sum_le_sum hsplit
      _ = _ + _ := Finset.sum_add_distrib
      _ ≤ scalarSumLen s w idxBase 48 U win + scalarSumLen s w idxBase 48 (U + 36) win := Nat.add_le_add hsub1 hsub2
      _ = _ := by omega
  rw [hsK]
  calc (∑ j ∈ range (nK k),
          if U - L ≤ k * off + s * (j + k) ∧ k * off + s * j ≤ U + k * s + 1 then wK sm k j else 0)
      ≤ ∑ j ∈ range (nK k),
          ((if U - L ≤ k * off + s * (j + k) ∧ k * off + s * j ≤ U + k * s + 1
            then readFineAt s w idxBase (k * off + s * j) win else 0 : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hc
        · unfold wK
          have hmul : s * (j + k) = s * j + k * s := by ring
          have hf := hf_hi j (by omega) (by omega)
          rw [hsh, pow_add, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right h2sh_pos, div_le_iff₀ h2p_pos]
          exact_mod_cast hf
        · simp
    _ = (((∑ j ∈ range (nK k),
          if U - L ≤ k * off + s * (j + k) ∧ k * off + s * j ≤ U + k * s + 1
          then readFineAt s w idxBase (k * off + s * j) win else 0) : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ _ := by
        rw [div_le_div_iff_of_pos_right h2sh_pos]; exact_mod_cast hsum_nat

end PenDomA
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem penEven_dom (sm : SplitMap) (k qCoeff shPen s w pSh idxBase win U : ℕ) (cs : List ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hsK : sK k = s)
    (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hU_lo : jMin ≤ U) (_hU_hi : U ≤ jMax)
    (hsh : shK k = pSh + shPen) (hlen : cs.length = 2 * s)
    (hcoeff : ∀ t < s,
      (cK k : ℝ) * ((s : ℝ) / 6) * cDM k * ((((t + 1 : ℕ) : ℝ) - deltaK k) / (s : ℝ)) ≤ (cs.getD (2 * s - 1 - t) 0 : ℝ) ∧
      (cK k : ℝ) * ((s : ℝ) / 6) * cDM k * ((((s - 1 - t : ℕ) : ℝ) + deltaK k) / (s : ℝ)) ≤ (cs.getD (s - 1 - t) 0 : ℝ))
    (hq_c : (cK k : ℝ) * ((s : ℝ) ^ 2 * (k : ℝ) / 24) ≤ (qCoeff : ℝ))
    (hf_hi : ∀ m : ℕ, U - 47 ≤ k * off + s * m → k * off + s * m ≤ U + 36 →
      fK sm k m ≤ readFineAt s w idxBase (k * off + s * m) win * 2 ^ pSh) :
    let dmW := scalarWDown s w idxBase (U + s - 6) win cs
    let q84 := scalarSumLen s w idxBase 48 (U + 36) win + scalarSumLen s w idxBase 48 U win
    (cK k : ℝ) * (penEvenK sm k U + qPenEvenK sm k U) ≤
      (((U * dmW + qCoeff * q84 + (2 ^ shPen - 1)) / 2 ^ shPen : ℕ) : ℝ) := by
  intro dmW q84
  have hs_pos : 0 < s := by rcases hs with rfl | rfl | rfl <;> omega
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have h2sh_pos : (0 : ℝ) < ((2 ^ shPen : ℕ) : ℝ) := by positivity
  have h2p_pos : (0 : ℝ) < ((2 ^ pSh : ℕ) : ℝ) := by positivity
  have hU_ge48 : 48 ≤ U := by have : 48 ≤ jMin := (by decide); omega
  have hceil : (((U * dmW + qCoeff * q84 : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) ≤
      (((U * dmW + qCoeff * q84 + (2 ^ shPen - 1)) / 2 ^ shPen : ℕ) : ℝ) := by
    rw [div_le_iff₀ h2sh_pos]
    have hpos := Nat.two_pow_pos shPen
    have hmod := Nat.div_add_mod (U * dmW + qCoeff * q84 + (2 ^ shPen - 1)) (2 ^ shPen)
    have hlt := Nat.mod_lt (U * dmW + qCoeff * q84 + (2 ^ shPen - 1)) hpos
    rw [mul_comm] at hmod
    exact_mod_cast (by omega : U * dmW + qCoeff * q84 ≤
      ((U * dmW + qCoeff * q84 + (2 ^ shPen - 1)) / 2 ^ shPen) * 2 ^ shPen)
  refine le_trans ?_ hceil
  have hα0 : 0 ≤ alphaEvenK k U := by
    unfold alphaEvenK mEvenK; linarith [Int.floor_le (((U : ℝ) - (k * off : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ))]
  have hα1 : alphaEvenK k U ≤ 1 := by
    unfold alphaEvenK mEvenK; linarith [Int.lt_floor_add_one (((U : ℝ) - (k * off : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ))]
  have hδ0 : 0 < deltaK k := by
    unfold deltaK eps1; have : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast (by omega : 0 < k)); positivity
  have hδ1 : deltaK k < 1 := by
    unfold deltaK eps1; have : (k : ℝ) ≤ 8 := (by exact_mod_cast hk8); linarith
  have hm_bounds : (U : ℤ) - (k * off : ℤ) - 5 - (s : ℤ) ≤ (s : ℤ) * mEvenK k U ∧
      (s : ℤ) * mEvenK k U ≤ (U : ℤ) - (k * off : ℤ) - 6 := by
    have hfl := Int.floor_le (((U : ℝ) - (k * off : ℝ) + deltaK k - 6) / (s : ℝ))
    have hlt := Int.lt_floor_add_one (((U : ℝ) - (k * off : ℝ) + deltaK k - 6) / (s : ℝ))
    have hm_def : (mEvenK k U : ℝ) = (⌊((U : ℝ) - (k * off : ℝ) + deltaK k - 6) / (s : ℝ)⌋ : ℤ) := by
      unfold mEvenK L; rw [hsK]; norm_num
    have h1 : ((s : ℤ) * mEvenK k U : ℝ) ≤ (U : ℝ) - (k * off : ℝ) + deltaK k - 6 := by
      have h1' := (le_div_iff₀ hsR).mp hfl
      rw [hm_def]; push_cast; linarith
    have h2 : (U : ℝ) - (k * off : ℝ) + deltaK k - 6 < ((s : ℤ) * (mEvenK k U + 1) : ℝ) := by
      have h2' := (div_lt_iff₀ hsR).mp hlt
      rw [hm_def]; push_cast; linarith
    constructor
    · have : ((U : ℤ) - (k * off : ℤ) - 6 - (s : ℤ) : ℝ) < ((s : ℤ) * mEvenK k U : ℝ) := by
        push_cast at h2 ⊢; linarith
      have hltZ : (U : ℤ) - (k * off : ℤ) - 6 - (s : ℤ) < (s : ℤ) * mEvenK k U := by exact_mod_cast this
      omega
    · have : ((s : ℤ) * mEvenK k U : ℝ) < ((U : ℤ) - (k * off : ℤ) - 5 : ℝ) := by
        push_cast at h1 ⊢; linarith
      have hltZ : (s : ℤ) * mEvenK k U < (U : ℤ) - (k * off : ℤ) - 5 := by exact_mod_cast this
      omega
  set m := mEvenK k U
  set tZ : ℤ := (k * off : ℤ) + (s : ℤ) * m - ((U : ℤ) - 5 - (s : ℤ))
  have htZ_lo : 0 ≤ tZ := by dsimp [tZ]; omega
  have htZ_hi : tZ < (s : ℤ) := by dsimp [tZ]; omega
  set t := tZ.toNat
  have ht_cast : (t : ℤ) = tZ := Int.toNat_of_nonneg htZ_lo
  have ht_lt : t < s := by omega
  have hα_eq : alphaEvenK k U = (((s - 1 - t : ℕ) : ℝ) + deltaK k) / (s : ℝ) := by
    unfold alphaEvenK L; rw [hsK]
    have hdiff : (U : ℝ) - (k * off : ℝ) - 6 - (s : ℝ) * (m : ℝ) = ((s - 1 - t : ℕ) : ℝ) := by
      have hz : (U : ℤ) - (k * off : ℤ) - 6 - (s : ℤ) * m = ((s - 1 - t : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : t ≤ s - 1), Nat.cast_sub (by omega : 1 ≤ s)]; omega
      have hR : (((U : ℤ) - (k * off : ℤ) - 6 - (s : ℤ) * m : ℤ) : ℝ) = (((s - 1 - t : ℕ) : ℤ) : ℝ) :=
        congrArg Int.cast hz
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hR
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6]; field_simp [hsR.ne']; linarith
  have h1α_eq : 1 - alphaEvenK k U = (((t + 1 : ℕ) : ℝ) - deltaK k) / (s : ℝ) := by
    rw [hα_eq, Nat.cast_sub (by omega : t ≤ s - 1), Nat.cast_sub (by omega : 1 ≤ s)]
    push_cast; field_simp [hsR.ne']; ring
  set C : ℝ := (cK k : ℝ) * ((s : ℝ) / 6) * cDM k
  have hC_nn : 0 ≤ C := by dsimp [C]; unfold cK cDM; positivity
  set dL := 2 * s - 1 - t
  set dR := s - 1 - t
  have hcLR := hcoeff t ht_lt
  have hC_L : C * (1 - alphaEvenK k U) ≤ (cs.getD dL 0 : ℝ) := by rw [h1α_eq]; exact hcLR.1
  have hC_R : C * alphaEvenK k U ≤ (cs.getD dR 0 : ℝ) := by rw [hα_eq]; exact hcLR.2
  have htermL : wKInt sm k m ≤
      ((readFineAt s w idxBase (U + s - 6 - dL) win : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
    unfold wKInt; split_ifs with hm0
    · unfold wK
      have hpos : k * off + s * m.toNat = U + s - 6 - dL := by
        have hpZ : ((k * off + s * m.toNat : ℕ) : ℤ) = (k * off : ℤ) + (s : ℤ) * m := by
          push_cast; rw [Int.toNat_of_nonneg hm0]
        omega
      have hf := hf_hi m.toNat (by omega) (by omega)
      rw [hpos] at hf
      rw [hsh, pow_add, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right h2sh_pos, div_le_iff₀ h2p_pos]
      exact_mod_cast hf
    · positivity
  have htermR : wKInt sm k (m + 1) ≤
      ((readFineAt s w idxBase (U + s - 6 - dR) win : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
    unfold wKInt; split_ifs with hm1
    · unfold wK
      have hpos : k * off + s * (m + 1).toNat = U + s - 6 - dR := by
        have hpZ : ((k * off + s * (m + 1).toNat : ℕ) : ℤ) = (k * off : ℤ) + (s : ℤ) * (m + 1) := by
          push_cast; rw [Int.toNat_of_nonneg hm1]
        have : (s : ℤ) * (m + 1) = (s : ℤ) * m + (s : ℤ) := by ring
        omega
      have hf := hf_hi (m + 1).toNat (by omega) (by omega)
      rw [hpos] at hf
      rw [hsh, pow_add, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right h2sh_pos, div_le_iff₀ h2p_pos]
      exact_mod_cast hf
    · positivity
  have hpair := sum_two_weighted_le_scalarWDown s w idxBase (U + s - 6) win cs dL dR
    (by omega) (by omega) (by omega)
  have hpen1 : (cK k : ℝ) * penEvenK sm k U ≤ ((U * dmW : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
    unfold penEvenK L; rw [hsK]
    have h1 := mul_le_mul_of_nonneg_left htermL (mul_nonneg hC_nn (by linarith : 0 ≤ 1 - alphaEvenK k U))
    have h2 := mul_le_mul_of_nonneg_left htermR (mul_nonneg hC_nn hα0)
    have h3 : (C * (1 - alphaEvenK k U)) * (readFineAt s w idxBase (U + s - 6 - dL) win : ℝ) ≤
        (cs.getD dL 0 : ℝ) * (readFineAt s w idxBase (U + s - 6 - dL) win : ℝ) :=
      mul_le_mul_of_nonneg_right hC_L (Nat.cast_nonneg _)
    have h4 : (C * alphaEvenK k U) * (readFineAt s w idxBase (U + s - 6 - dR) win : ℝ) ≤
        (cs.getD dR 0 : ℝ) * (readFineAt s w idxBase (U + s - 6 - dR) win : ℝ) :=
      mul_le_mul_of_nonneg_right hC_R (Nat.cast_nonneg _)
    have hpairR : (cs.getD dL 0 : ℝ) * (readFineAt s w idxBase (U + s - 6 - dL) win : ℝ) +
        (cs.getD dR 0 : ℝ) * (readFineAt s w idxBase (U + s - 6 - dR) win : ℝ) ≤ (dmW : ℝ) := by
      exact_mod_cast hpair
    have hcomb : C * ((1 - alphaEvenK k U) * wKInt sm k m + alphaEvenK k U * wKInt sm k (m + 1)) ≤
        (dmW : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
      have hdiv : ((C * (1 - alphaEvenK k U)) * (readFineAt s w idxBase (U + s - 6 - dL) win : ℝ) +
          (C * alphaEvenK k U) * (readFineAt s w idxBase (U + s - 6 - dR) win : ℝ)) / ((2 ^ shPen : ℕ) : ℝ) ≤
          (dmW : ℝ) / ((2 ^ shPen : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2sh_pos.le
      calc C * ((1 - alphaEvenK k U) * wKInt sm k m + alphaEvenK k U * wKInt sm k (m + 1))
          = (C * (1 - alphaEvenK k U)) * wKInt sm k m + (C * alphaEvenK k U) * wKInt sm k (m + 1) := by ring
        _ ≤ _ + _ := add_le_add h1 h2
        _ = ((C * (1 - alphaEvenK k U)) * (readFineAt s w idxBase (U + s - 6 - dL) win : ℝ) +
              (C * alphaEvenK k U) * (readFineAt s w idxBase (U + s - 6 - dR) win : ℝ)) / ((2 ^ shPen : ℕ) : ℝ) := by ring
        _ ≤ (dmW : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := hdiv
    have hmul := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg U)
    calc (cK k : ℝ) * ((s : ℝ) * (U : ℝ) / 6 * cDM k *
            ((1 - alphaEvenK k U) * wKInt sm k m + alphaEvenK k U * wKInt sm k (m + 1)))
        = (U : ℝ) * (C * ((1 - alphaEvenK k U) * wKInt sm k m + alphaEvenK k U * wKInt sm k (m + 1))) := by
            dsimp [C]; ring
      _ ≤ (U : ℝ) * ((dmW : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) := hmul
      _ = ((U * dmW : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by push_cast; ring
  have hqsum := penEven_qsum_le sm k shPen s w pSh idxBase win U hs hsK hk8 hU_ge48 hsh hf_hi
  have hpen2 : (cK k : ℝ) * qPenEvenK sm k U ≤ ((qCoeff * q84 : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by
    unfold qPenEvenK L
    have hnn : 0 ≤ ∑ j ∈ range (nK k),
        if U - 6 ≤ k * off + sK k * (j + k) ∧ k * off + sK k * j ≤ U + k * sK k + 1 then wK sm k j else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs; exact div_nonneg (Nat.cast_nonneg _) (by positivity); exact le_refl 0
    have hpre : (cK k : ℝ) * ((s : ℝ) ^ 2 * (k : ℝ) / (4 * 6)) ≤ (qCoeff : ℝ) := by
      have : (4 : ℝ) * 6 = 24 := by norm_num
      rw [this]; exact hq_c
    rw [hsK] at hnn ⊢
    calc (cK k : ℝ) * ((s : ℝ) ^ 2 * (k : ℝ) / (4 * 6) * _)
        = ((cK k : ℝ) * ((s : ℝ) ^ 2 * (k : ℝ) / (4 * 6))) * _ := by ring
      _ ≤ (qCoeff : ℝ) * ((q84 : ℝ) / ((2 ^ shPen : ℕ) : ℝ)) :=
          mul_le_mul hpre (by simpa [L, hsK, q84, Nat.cast_add] using hqsum) hnn (Nat.cast_nonneg _)
      _ = ((qCoeff * q84 : ℕ) : ℝ) / ((2 ^ shPen : ℕ) : ℝ) := by push_cast; ring
  have htot := add_le_add hpen1 hpen2
  rw [mul_add]
  refine htot.trans (le_of_eq ?_)
  push_cast; ring

end PenDomB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem getLaneW_sliceWin (w startIdx count i win : ℕ) (hi : i < count) :
    getLaneW w i (sliceWin w startIdx count win) = getLaneW w (Nat.add startIdx i) win := by
  unfold getLaneW sliceWin
  apply Nat.eq_of_testBit_eq
  intro p
  rw [onesMask_eq, show Nat.shiftLeft 1 w = 1 <<< w from rfl, Nat.one_shiftLeft]
  change ((win >>> (w * startIdx) &&& (2 ^ (w * count) - 1)) >>> (w * i) &&& (2 ^ w - 1)).testBit p =
    (win >>> (w * (startIdx + i)) &&& (2 ^ w - 1)).testBit p
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < w
  · have hbound : w * i + p < w * count := by
      have h := mul_add_lt_mul_of_lt hi hp; exact h
    have hp_t : decide (p < w) = true := decide_eq_true hp
    have hb_t : decide (w * i + p < w * count) = true := decide_eq_true hbound
    rw [hp_t, hb_t, Bool.and_true, Bool.and_true, Bool.and_true]
    have hidx : w * startIdx + (w * i + p) = w * (startIdx + i) + p := by
      rw [Nat.mul_add, Nat.add_assoc]
    rw [hidx]
  · have hp_f : decide (p < w) = false := decide_eq_false hp
    rw [hp_f, Bool.and_false, Bool.and_false]

theorem readFineWin_eq (s w idxBase startIdx count win pos : ℕ)
    (hlo : Nat.blt pos idxBase = false →
      startIdx ≤ (let rel := Nat.sub pos idxBase
        if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2))
    (hhi : Nat.blt pos idxBase = false →
      (let rel := Nat.sub pos idxBase
        if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2) <
        Nat.add startIdx count) :
    readFineWin s w idxBase startIdx (sliceWin w startIdx count win) pos =
      readFineAt s w idxBase pos win := by
  unfold readFineWin readFineAt
  by_cases ha : Nat.beq (Nat.land pos (Nat.sub s 1)) 0 = true
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases hb : Nat.blt pos idxBase = true
    · rw [ite_eq_left hb, ite_eq_left hb]
    · have hbf : Nat.blt pos idxBase = false := Bool.eq_false_iff.mpr hb
      rw [ite_eq_right hb, ite_eq_right hb]
      have h1 := hlo hbf
      have h2 := hhi hbf
      have h1' : startIdx ≤ (if Nat.beq s 1 then pos - idxBase
          else if Nat.beq s 2 then (pos - idxBase) >>> 1 else (pos - idxBase) >>> 2) := h1
      have h2' : (if Nat.beq s 1 then pos - idxBase
          else if Nat.beq s 2 then (pos - idxBase) >>> 1 else (pos - idxBase) >>> 2) < startIdx + count := h2
      have hlt : Nat.sub (let rel := Nat.sub pos idxBase
          if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2)
          startIdx < count := by
        change (if Nat.beq s 1 then pos - idxBase
          else if Nat.beq s 2 then (pos - idxBase) >>> 1 else (pos - idxBase) >>> 2) - startIdx < count
        omega
      have hadd := nat_add_sub_eq_of_le h1
      change getLaneW w (Nat.sub _ startIdx) (sliceWin w startIdx count win) = getLaneW w _ win
      rw [getLaneW_sliceWin w startIdx count _ win hlt, hadd]
  · rw [ite_eq_right ha, ite_eq_right ha]

theorem scalarOddMCurFast_go_eq (s w idxBase U win : ℕ) (hge : Nat.add idxBase 5 ≤ U) :
    ∀ d sXW sW : ℕ, d ≤ 6 →
      scalarOddMCurFast.go s w idxBase U (posToC s idxBase (Nat.sub U 5))
        (sliceWinPos s w idxBase (Nat.sub U 5) U win) d sXW sW =
      scalarOddMCur.go s w idxBase U win d sXW sW := by
  intro d
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro sXW sW hd
    unfold scalarOddMCurFast.go scalarOddMCur.go
    have hbd := odd_mcur_bounds hge hd
    have hmax : Nat.blt U idxBase = false := blt_false_of_le hbd.2.2.2
    have hc1 := posToC_le s idxBase (Nat.sub U 5) (Nat.sub U d) hbd.2.1 hbd.1
    have hc2 := le_posToC s idxBase (Nat.sub U d) U hbd.2.2.1 hbd.1
    have hc_lt := lt_add_sub_add_one hc1 hc2
    have hsw : sliceWinPos s w idxBase (Nat.sub U 5) U win =
        sliceWin w (posToC s idxBase (Nat.sub U 5))
          (Nat.add (Nat.sub (posToC s idxBase U) (posToC s idxBase (Nat.sub U 5))) 1) win := by
      unfold sliceWinPos; simp only [hmax]; rfl
    have heq : getLaneW w
        (Nat.sub
          (let rel := Nat.sub (Nat.sub U d) idxBase
           if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2)
          (posToC s idxBase (Nat.sub U 5)))
        (sliceWinPos s w idxBase (Nat.sub U 5) U win) =
        getLaneW w
          (let rel := Nat.sub (Nat.sub U d) idxBase
           if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2)
          win := by
      rw [hsw]
      have hc_lt' : Nat.sub
          (let rel := Nat.sub (Nat.sub U d) idxBase
           if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2)
          (posToC s idxBase (Nat.sub U 5)) <
          Nat.add (Nat.sub (posToC s idxBase U) (posToC s idxBase (Nat.sub U 5))) 1 := by
        simp only [nadd_eq, nsub_eq] at hc_lt ⊢; omega
      rw [getLaneW_sliceWin w (posToC s idxBase (Nat.sub U 5)) _ _ win hc_lt',
        nat_add_sub_eq_of_le hc1]
    simp only [heq]
    exact ih _ _ (Nat.le_of_succ_le hd)

theorem prev5FineFast_eq (w idx0 U0 win : ℕ) (hidx : 5 ≤ idx0) :
    prev5FineFast w idx0 U0 win = prev5Fine w idx0 U0 win := by
  have he := prev5_idx_eq hidx
  have h0 := getLaneW_sliceWin w (Nat.sub idx0 5) 5 0 win (by decide)
  have h1 := getLaneW_sliceWin w (Nat.sub idx0 5) 5 1 win (by decide)
  have h2 := getLaneW_sliceWin w (Nat.sub idx0 5) 5 2 win (by decide)
  have h3 := getLaneW_sliceWin w (Nat.sub idx0 5) 5 3 win (by decide)
  have h4 := getLaneW_sliceWin w (Nat.sub idx0 5) 5 4 win (by decide)
  rw [he.1] at h0; rw [he.2.1] at h1; rw [he.2.2.1] at h2; rw [he.2.2.2.1] at h3; rw [he.2.2.2.2] at h4
  simp only [prev5FineFast, prev5Fine, h0, h1, h2, h3, h4]

theorem prev5S2Fast_eq (c0 U0 win : ℕ) (hc : 2 ≤ c0) :
    prev5S2Fast c0 U0 win = prev5S2 c0 U0 win := by
  have he := prev5S2_idx_eq hc
  have h0 := getLaneW_sliceWin 36 (Nat.sub c0 2) 2 0 win (by decide)
  have h1 := getLaneW_sliceWin 36 (Nat.sub c0 2) 2 1 win (by decide)
  rw [he.1] at h0; rw [he.2] at h1
  simp only [prev5S2Fast, prev5S2, h0, h1]

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem cm_m2_eq (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400) :
    (mkCertMask w rows).m2 = MulCert.rep (2 * w) (rows * 16384) (2 ^ w - 1) := by
  change repBin (Nat.shiftLeft w 1) (Nat.shiftRight (Nat.mul rows R) 1) (onesMask w) = _
  have hR : R = 2 * 16384 := by decide
  have hL2 : Nat.shiftRight (Nat.mul rows R) 1 = rows * 16384 := by
    change (rows * R) >>> 1 = rows * 16384; rw [Nat.shiftRight_eq_div_pow, hR]; omega
  have hw2 : Nat.shiftLeft w 1 = 2 * w := by change w <<< 1 = 2 * w; rw [Nat.shiftLeft_eq]; ring
  rw [hL2, hw2, onesMask_eq]
  exact repBin_eq_rep (2 * w) (rows * 16384) (2 ^ w - 1) (by omega) (by
    have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w; omega) (by omega)

theorem cm_m4_eq (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400) :
    (mkCertMask w rows).m4 = MulCert.rep (4 * w) (rows * 8192) ((1 <<< w) - 1) := by
  change repBin (Nat.shiftLeft w 2) (Nat.shiftRight (Nat.mul rows R) 2) (onesMask w) = _
  have hR : R = 4 * 8192 := by decide
  have hL4 : Nat.shiftRight (Nat.mul rows R) 2 = rows * 8192 := by
    change (rows * R) >>> 2 = rows * 8192; rw [Nat.shiftRight_eq_div_pow, hR]; omega
  have hw4 : Nat.shiftLeft w 2 = 4 * w := by change w <<< 2 = 4 * w; rw [Nat.shiftLeft_eq]; ring
  rw [hL4, hw4]
  exact repBin_eq_rep (4 * w) (rows * 8192) ((1 <<< w) - 1) (by omega) (by
    rw [Nat.one_shiftLeft]
    have hle : 2 ^ w ≤ 2 ^ (4 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w; omega) (by omega)

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem cm_lsbM_eq (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400) :
    (mkCertMask w rows).lsbM = MulCert.rep w (rows * R) 1 := by
  change repBin w (Nat.mul rows R) 1 = _
  have hR : R = 32768 := by decide
  exact repBin_eq_rep w (rows * R) 1 (by omega) (Nat.one_lt_two_pow (by omega)) (by rw [hR]; omega)

end BandFastA6
end T784G4.Stage2

end
