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
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem polyOf_pow_coeff_pbPMF (N : ℕ) (h : ℕ → ℕ) (q : ℝ) (hq : 0 < q)
    (b : Atom B → ℕ) (t : Atom B → ℝ)
    (hspec : ∀ i : ℕ, ((if i < N then h i else 0 : ℕ) : ℝ) / q =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) i) :
    ∀ (k j : ℕ), (((polyOf N h ^ k).coeff j : ℕ) : ℝ) / q ^ k =
      ∑ vec : Fin k → Atom B, pbPMFAt b t vec j := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [pow_zero, pow_zero, div_one, Polynomial.coeff_one]
    simp only [pbPMFAt, Fin.sum_univ_zero, List.ofFn_zero, Nat.add_zero, Nat.sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    by_cases hj : j = 0
    · subst hj; simp [pbPMF]
    · have hnot : ¬ (0 ≤ j ∧ j ≤ 0) := by omega
      simp [hj, hnot]
  | succ k ih =>
    intro j
    have hqne : q ≠ 0 := hq.ne'
    have hqkne : q ^ k ≠ 0 := pow_ne_zero k hqne
    rw [pow_succ, Polynomial.coeff_mul, Nat.cast_sum, Finset.sum_div]
    have hterm : ∀ x ∈ antidiagonal j,
        ((((polyOf N h ^ k).coeff x.1 * (polyOf N h).coeff x.2 : ℕ) : ℝ) / q ^ (k + 1)) =
        (∑ vec : Fin k → Atom B, pbPMFAt b t vec x.1) *
        (∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2) := by
      intro x _
      rw [Nat.cast_mul, pow_succ, mul_div_mul_comm, ih x.1, polyOf_coeff, hspec x.2]
    rw [Finset.sum_congr rfl hterm]
    have hswap :
        ∑ x ∈ antidiagonal j,
          (∑ vec : Fin k → Atom B, pbPMFAt b t vec x.1) *
          (∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2) =
        ∑ a : Atom B, ∑ vec : Fin k → Atom B,
          ∑ x ∈ antidiagonal j,
            pbPMFAt b t vec x.1 * T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2 := by
      trans (∑ x ∈ antidiagonal j, ∑ a : Atom B, ∑ vec : Fin k → Atom B,
          pbPMFAt b t vec x.1 * T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        trans (∑ vec : Fin k → Atom B, ∑ a : Atom B,
            pbPMFAt b t vec x.1 * T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2)
        · refine Finset.sum_congr rfl fun vec _ => Finset.mul_sum _ _ _
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ (a : Atom B) (vec : Fin k → Atom B),
        ∑ x ∈ antidiagonal j,
          pbPMFAt b t vec x.1 * T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2 =
        pbPMFAt b t (Fin.cons a vec) j := by
      intro a vec
      rw [pbPMFAt_cons]
      have hsplit : ∀ x ∈ antidiagonal j,
          pbPMFAt b t vec x.1 * T784G4.Stage2.HatCoarsen.split2pt (b a) (t a) x.2 =
          (if x.2 = b a then (1 - t a) * pbPMFAt b t vec x.1 else 0) +
          (if x.2 = b a + 1 then t a * pbPMFAt b t vec x.1 else 0) := by
        intro x _
        unfold T784G4.Stage2.HatCoarsen.split2pt
        split_ifs <;> first | omega | ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hs1 : ∑ x ∈ antidiagonal j, (if x.2 = b a then (1 - t a) * pbPMFAt b t vec x.1 else 0) =
          (1 - t a) * (if b a ≤ j then pbPMFAt b t vec (j - b a) else 0) := by
        by_cases hle : b a ≤ j
        · rw [ite_eq_left hle, Finset.sum_eq_single (j - b a, b a)]
          · simp
          · intro x hx hne
            have hsum := HasAntidiagonal.mem_antidiagonal.mp hx
            have hx2 : x.2 ≠ b a := fun e => hne (Prod.ext (by omega) e)
            simp [hx2]
          · intro hnot
            exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
        · rw [ite_eq_right hle, mul_zero]
          apply Finset.sum_eq_zero
          intro x hx
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hx
          have hx2 : x.2 ≠ b a := by omega
          simp [hx2]
      have hs2 : ∑ x ∈ antidiagonal j, (if x.2 = b a + 1 then t a * pbPMFAt b t vec x.1 else 0) =
          t a * (if b a + 1 ≤ j then pbPMFAt b t vec (j - (b a + 1)) else 0) := by
        by_cases hle : b a + 1 ≤ j
        · rw [ite_eq_left hle, Finset.sum_eq_single (j - (b a + 1), b a + 1)]
          · simp
          · intro x hx hne
            have hsum := HasAntidiagonal.mem_antidiagonal.mp hx
            have hx2 : x.2 ≠ b a + 1 := fun e => hne (Prod.ext (by omega) e)
            simp [hx2]
          · intro hnot
            exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
        · rw [ite_eq_right hle, mul_zero]
          apply Finset.sum_eq_zero
          intro x hx
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hx
          have hx2 : x.2 ≠ b a + 1 := by omega
          simp [hx2]
      rw [hs1, hs2]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Atom B)) _ _ fun p => rfl

theorem hat2_h1_split2pt (sm : SplitMap) (c : ℕ) :
    ((if c < lenB / 2 + 1 then hat2 sm.h1 c else 0 : ℕ) : ℝ) / (32 : ℝ) =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (bin2 sm (atomVal a)) (theta2 sm (atomVal a)) c := by
  have hspec0 : ∀ i : ℕ, ((sm.h1 i : ℝ) / (16 : ℝ)) =
      ∑ a ∈ (Finset.univ : Finset (Atom B)),
        T784G4.Stage2.HatCoarsen.split2pt (sm.bin (atomVal a)) (sm.theta (atomVal a)) i := by
    intro i
    have h := sm_h1_split2pt sm i
    by_cases hi : i < lenB
    · simpa [hi] using h
    · rw [sm.h1_zero i (by omega), Nat.cast_zero, zero_div]
      simpa [hi] using h
  have h2 := T784G4.Stage2.HatCoarsen.hat2_splitMap_spec Finset.univ
    (fun a : Atom B => sm.bin (atomVal a)) (fun a : Atom B => sm.theta (atomVal a))
    sm.h1 16 (by norm_num) hspec0 c
  rw [show (2 * 16 : ℝ) = 32 by norm_num, ← hat2_eq_hat2Fn] at h2
  have h2' : ((hat2 sm.h1 c : ℝ) / 32) =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (bin2 sm (atomVal a)) (theta2 sm (atomVal a)) c := by
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rfl
  by_cases hc : c < lenB / 2 + 1
  · rw [ite_eq_left hc, h2']
  · rw [ite_eq_right hc, Nat.cast_zero, zero_div]
    have hzero : hat2 sm.h1 c = 0 := by
      unfold hat2
      have hc1 : lenB ≤ 2 * c - 1 := by omega
      have hc2 : lenB ≤ 2 * c := by omega
      have hc3 : lenB ≤ 2 * c + 1 := by omega
      rw [sm.h1_zero (2 * c) hc2, sm.h1_zero (2 * c + 1) hc3]
      split_ifs <;> simp [sm.h1_zero _ hc1]
    rw [← h2', hzero, Nat.cast_zero, zero_div]

theorem hat4_h1_split2pt (sm : SplitMap) (c : ℕ) :
    ((if c < lenB / 4 + 2 then hat4 sm.h1 c else 0 : ℕ) : ℝ) / (64 : ℝ) =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (bin4 sm (atomVal a)) (theta4 sm (atomVal a)) c := by
  have hspec0 : ∀ i : ℕ, ((sm.h1 i : ℝ) / (16 : ℝ)) =
      ∑ a ∈ (Finset.univ : Finset (Atom B)),
        T784G4.Stage2.HatCoarsen.split2pt (sm.bin (atomVal a)) (sm.theta (atomVal a)) i := by
    intro i
    have h := sm_h1_split2pt sm i
    by_cases hi : i < lenB
    · simpa [hi] using h
    · rw [sm.h1_zero i (by omega), Nat.cast_zero, zero_div]
      simpa [hi] using h
  have h4 := T784G4.Stage2.HatCoarsen.hat4_splitMap_spec Finset.univ
    (fun a : Atom B => sm.bin (atomVal a)) (fun a : Atom B => sm.theta (atomVal a))
    sm.h1 16 (by norm_num) hspec0 c
  rw [show (4 * 16 : ℝ) = 64 by norm_num, ← hat4_eq_hat4Fn] at h4
  have h4' : ((hat4 sm.h1 c : ℝ) / 64) =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (bin4 sm (atomVal a)) (theta4 sm (atomVal a)) c := by
    rw [h4]
    refine Finset.sum_congr rfl fun a _ => ?_
    rfl
  by_cases hc : c < lenB / 4 + 2
  · rw [ite_eq_left hc, h4']
  · rw [ite_eq_right hc, Nat.cast_zero, zero_div]
    have hzero : hat4 sm.h1 c = 0 := by
      have hhat2_zero : ∀ u, lenB / 2 + 1 ≤ u → hat2 sm.h1 u = 0 := by
        intro u hu
        unfold hat2
        have h1 : lenB ≤ 2 * u - 1 := by omega
        have h2 : lenB ≤ 2 * u := by omega
        have h3 : lenB ≤ 2 * u + 1 := by omega
        rw [sm.h1_zero (2 * u) h2, sm.h1_zero (2 * u + 1) h3]
        split_ifs <;> simp [sm.h1_zero _ h1]
      unfold hat4
      change (if c = 0 then 0 else hat2 sm.h1 (2 * c - 1)) + 2 * hat2 sm.h1 (2 * c) + hat2 sm.h1 (2 * c + 1) = 0
      have hu1 : lenB / 2 + 1 ≤ 2 * c - 1 := by omega
      have hu2 : lenB / 2 + 1 ≤ 2 * c := by omega
      have hu3 : lenB / 2 + 1 ≤ 2 * c + 1 := by omega
      rw [hhat2_zero (2 * c) hu2, hhat2_zero (2 * c + 1) hu3]
      split_ifs <;> simp [hhat2_zero _ hu1]
    rw [← h4', hzero, Nat.cast_zero, zero_div]

theorem wK_eq_pbPMF (sm : SplitMap) (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (j : ℕ) :
    wK sm k j = ∑ vec : Fin k → Atom B, pbPMFAt (binK sm k) (thetaK sm k) vec j := by
  unfold wK fK shK binK thetaK
  by_cases h3 : k ≤ 3
  · simp only [h3, ite_true]
    have hpow : ((2 ^ (4 * k) : ℕ) : ℝ) = (16 : ℝ) ^ k := by
      rw [pow_mul]; push_cast; norm_num
    rw [hpow]
    exact polyOf_pow_coeff_pbPMF lenB sm.h1 16 (by norm_num)
      (fun a => sm.bin (atomVal a)) (fun a => sm.theta (atomVal a)) (sm_h1_split2pt sm) k j
  · by_cases h5 : k ≤ 5
    · simp only [h3, h5, ite_false, ite_true]
      have hpow : ((2 ^ (5 * k) : ℕ) : ℝ) = (32 : ℝ) ^ k := by
        rw [pow_mul]; push_cast; norm_num
      rw [hpow]
      exact polyOf_pow_coeff_pbPMF (lenB / 2 + 1) (hat2 sm.h1) 32 (by norm_num)
        (fun a => bin2 sm (atomVal a)) (fun a => theta2 sm (atomVal a)) (hat2_h1_split2pt sm) k j
    · simp only [h3, h5, ite_false]
      have hpow : ((2 ^ (6 * k) : ℕ) : ℝ) = (64 : ℝ) ^ k := by
        rw [pow_mul]; push_cast; norm_num
      rw [hpow]
      exact polyOf_pow_coeff_pbPMF (lenB / 4 + 2) (hat4 sm.h1) 64 (by norm_num)
        (fun a => bin4 sm (atomVal a)) (fun a => theta4 sm (atomVal a)) (hat4_h1_split2pt sm) k j

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem sliceFine12_word (startBin nBins : ℕ) (hn : nBins ≤ L1) :
    sliceFine12 startBin nBins = word (2 ^ 12) nBins (fun i => T784G4.Stage1.splitMap.h1 (startBin + i)) := by
  have hv := T784G4.Stage1.baseData_valid
  rcases hv with ⟨h0, h1, h2, _, _, _⟩
  rw [cw_word_eq_mc] at h0 h1 h2
  have hW1 : W1 = 12 := rfl
  rw [hW1] at h0 h1 h2
  have hsm_lt : ∀ i, T784G4.Stage1.splitMap.h1 i < 2 ^ 12 := by
    intro i
    by_cases hi : i < lenB
    · exact T784G4.Stage1.splitMap.h1_lt i hi
    · rw [T784G4.Stage1.splitMap.h1_zero i (by omega)]; norm_num
  have hlenB : 3 * L1 = lenB := by decide
  have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold sliceFine12
  extract_lets c0 c1 c2 L1x2 L1x3 endBin loN1 hiN1 off1 end1 loN2 hiN2
  have hc0 : c0 = T784G4.Stage1.baseData.h1_0 := rfl
  have hc1 : c1 = T784G4.Stage1.baseData.h1_1 := rfl
  have hc2 : c2 = T784G4.Stage1.baseData.h1_2 := rfl
  have hL1x2 : L1x2 = L1 + L1 := rfl
  have hL1x3 : L1x3 = L1 + L1 + L1 := rfl
  split_ifs with hlt1 hle1 hlt2 hle2 hlt3
  · have hlt1' : startBin < L1 := by simpa [Nat.blt_eq] using hlt1
    have hle1' : startBin + nBins ≤ L1 := by simpa [endBin, Nat.ble_eq] using hle1
    rw [hc0]
    exact sliceOne12_word _ L1 startBin nBins _ (fun i _ => hsm_lt _) hle1' h0
  · have hlt1' : startBin < L1 := by simpa [Nat.blt_eq] using hlt1
    have hle1' : ¬ (startBin + nBins ≤ L1) := by simpa [endBin, Nat.ble_eq] using hle1
    have hlo1 : loN1 = L1 - startBin := rfl
    have hhi1 : hiN1 = nBins - (L1 - startBin) := rfl
    rw [hc0, hc1, hlo1, hhi1]
    have hs1 := sliceOne12_word _ L1 startBin (L1 - startBin) _ (fun i _ => hsm_lt _) (by omega) h0
    have hs2 := sliceOne12_word _ L1 0 (nBins - (L1 - startBin)) (fun i => T784G4.Stage1.splitMap.h1 (L1 + i))
      (fun i _ => hsm_lt _) (by omega) h1
    rw [hs1, hs2, lor_shift_word_concat 12 (L1 - startBin) (nBins - (L1 - startBin)) _ _ (fun i _ => hsm_lt _)]
    rw [show (L1 - startBin) + (nBins - (L1 - startBin)) = nBins by omega]
    apply word_congr; intro i hi
    split_ifs with h
    · rfl
    · exact congrArg T784G4.Stage1.splitMap.h1 (by omega)
  · have hlt1' : ¬ (startBin < L1) := by simpa [Nat.blt_eq] using hlt1
    have hlt2' : startBin < L1 + L1 := by simpa [hL1x2, Nat.blt_eq] using hlt2
    have hle2' : startBin - L1 + nBins ≤ L1 := by simpa [off1, end1, Nat.ble_eq] using hle2
    have hoff1 : off1 = startBin - L1 := rfl
    rw [hc1, hoff1]
    have hs := sliceOne12_word _ L1 (startBin - L1) nBins (fun i => T784G4.Stage1.splitMap.h1 (L1 + i))
      (fun i _ => hsm_lt _) hle2' h1
    rw [hs]; apply word_congr; intro i _; exact congrArg T784G4.Stage1.splitMap.h1 (by omega)
  · have hlt1' : ¬ (startBin < L1) := by simpa [Nat.blt_eq] using hlt1
    have hlt2' : startBin < L1 + L1 := by simpa [hL1x2, Nat.blt_eq] using hlt2
    have hle2' : ¬ (startBin - L1 + nBins ≤ L1) := by simpa [off1, end1, Nat.ble_eq] using hle2
    have hoff1 : off1 = startBin - L1 := rfl
    have hlo2 : loN2 = L1 - (startBin - L1) := rfl
    have hhi2 : hiN2 = nBins - (L1 - (startBin - L1)) := rfl
    rw [hc1, hc2, hlo2, hhi2, hoff1]
    have hs1 := sliceOne12_word _ L1 (startBin - L1) (L1 - (startBin - L1)) (fun i => T784G4.Stage1.splitMap.h1 (L1 + i))
      (fun i _ => hsm_lt _) (by omega) h1
    have hs2 := sliceOne12_word _ L1 0 (nBins - (L1 - (startBin - L1))) (fun i => T784G4.Stage1.splitMap.h1 (2 * L1 + i))
      (fun i _ => hsm_lt _) (by omega) h2
    rw [hs1, hs2, lor_shift_word_concat 12 (L1 - (startBin - L1)) (nBins - (L1 - (startBin - L1))) _ _ (fun i _ => hsm_lt _)]
    rw [show (L1 - (startBin - L1)) + (nBins - (L1 - (startBin - L1))) = nBins by omega]
    apply word_congr; intro i hi
    split_ifs with h
    · exact congrArg T784G4.Stage1.splitMap.h1 (by omega)
    · exact congrArg T784G4.Stage1.splitMap.h1 (by omega)
  · have hlt2' : ¬ (startBin < L1 + L1) := by simpa [hL1x2, Nat.blt_eq] using hlt2
    have hlt3' : startBin < L1 + L1 + L1 := by simpa [hL1x3, Nat.blt_eq] using hlt3
    rw [hc2, hL1x2, hsub]
    set off2 := startBin - (L1 + L1)
    by_cases hle : off2 + nBins ≤ L1
    · have hs := sliceOne12_word _ L1 off2 nBins (fun i => T784G4.Stage1.splitMap.h1 (2 * L1 + i))
        (fun i _ => hsm_lt _) hle h2
      rw [hs]; apply word_congr; intro i _; exact congrArg T784G4.Stage1.splitMap.h1 (by omega)
    · have hpad2 : T784G4.Stage1.baseData.h1_2 =
          word (2 ^ 12) (off2 + nBins) (fun i => T784G4.Stage1.splitMap.h1 (2 * L1 + i)) := by
        rw [h2, word_pad_zero 12 L1 (off2 + nBins - L1)
          (fun i => T784G4.Stage1.splitMap.h1 (2 * L1 + i))
          (fun j _ => T784G4.Stage1.splitMap.h1_zero _ (by omega))]
        exact congrArg (fun m => word (2 ^ 12) m (fun i => T784G4.Stage1.splitMap.h1 (2 * L1 + i))) (by omega)
      have hs := sliceOne12_word _ (off2 + nBins) off2 nBins (fun i => T784G4.Stage1.splitMap.h1 (2 * L1 + i))
        (fun i _ => hsm_lt _) (le_refl _) hpad2
      rw [hs]; apply word_congr; intro i _; exact congrArg T784G4.Stage1.splitMap.h1 (by omega)
  · have hlt3' : ¬ (startBin < L1 + L1 + L1) := by simpa [hL1x3, Nat.blt_eq] using hlt3
    symm
    exact word_zero _ _ (fun i _ => T784G4.Stage1.splitMap.h1_zero _ (by omega))

theorem c2h1_chunk48_word (cIdx : ℕ) :
    c2h1_chunk48 cIdx = word (2 ^ 48) L2h (fun c => hat2 T784G4.Stage1.splitMap.h1 (cIdx * L2h + c)) := by
  have hsm_lt : ∀ i, T784G4.Stage1.splitMap.h1 i < 2 ^ 12 := by
    intro i
    by_cases hi : i < lenB
    · exact T784G4.Stage1.splitMap.h1_lt i hi
    · rw [T784G4.Stage1.splitMap.h1_zero i (by omega)]; norm_num
  have hhat2_lt : ∀ c, T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 c < 2 ^ 48 := by
    intro c
    unfold T784G4.Stage2.HatCoarsen.hat2Fn
    split_ifs <;> (have := hsm_lt (2 * c - 1); have := hsm_lt (2 * c); have := hsm_lt (2 * c + 1); omega)
  have haux : ∀ (rem offC : ℕ) (acc : ℕ) (k : ℕ),
      acc = word (2 ^ 48) (k * 524288) (fun c => T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 (offC + c)) →
      hat2Chunked20Aux (T784G4.Stage2.HatCoarsen.masks12to48 20) (mkHatEvenMask2T 48 19)
        (T784G4.Stage2.HatCoarsen.mkHatMasks 48 19)
        rem (2 * (offC + k * 524288)) (48 * (k * 524288)) acc =
      word (2 ^ 48) ((k + rem) * 524288) (fun c => T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 (offC + c)) := by
    intro rem
    induction rem with
    | zero => intro offC acc k hacc; unfold hat2Chunked20Aux; rw [Nat.add_zero]; exact hacc
    | succ r ih =>
      intro offC acc k hacc
      unfold hat2Chunked20Aux
      dsimp only
      set posC := offC + k * 524288
      have hraw12 : sliceFine12 (2 * posC) 1048576 =
          word (2 ^ 12) 1048576 (fun i => T784G4.Stage1.splitMap.h1 (2 * posC + i)) :=
        sliceFine12_word (2 * posC) 1048576 (by decide)
      have hraw48 : T784G4.Stage2.HatCoarsen.expand12to48 20 (T784G4.Stage2.HatCoarsen.masks12to48 20) (sliceFine12 (2 * posC) 1048576) =
          word (2 ^ 48) 1048576 (fun i => T784G4.Stage1.splitMap.h1 (2 * posC + i)) := by
        rw [hraw12, mc_word_eq_hc]
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        have hs := T784G4.Stage2.HatCoarsen.expand12to48_sound 20
          (fun i => T784G4.Stage1.splitMap.h1 (2 * posC + i)) (fun i _ => hsm_lt _)
        rw [h20, ← mc_word_eq_hc] at hs
        rw [← mc_word_eq_hc]
        exact hs
      have hprev : (if Nat.beq (2 * posC) 0 then 0 else sliceFine12 (Nat.sub (2 * posC) 1) 1) =
          if posC = 0 then 0 else T784G4.Stage1.splitMap.h1 (2 * posC - 1) := by
        by_cases hp0 : posC = 0
        · rw [hp0]; simp
        · have hne : Nat.beq (2 * posC) 0 = false := nat_beq_false (by omega)
          rw [hne, ite_eq_right hp0]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [sliceFine12_word (Nat.sub (2 * posC) 1) 1 (by decide)]
          simp [word, T784G4.Stage2.MulCert.word]
      have hblk : T784G4.Stage2.HatCoarsen.hat2Word 48 19 (mkHatEvenMask2T 48 19)
            (T784G4.Stage2.HatCoarsen.mkHatMasks 48 19)
            (if Nat.beq (2 * posC) 0 then 0 else sliceFine12 (Nat.sub (2 * posC) 1) 1)
            (T784G4.Stage2.HatCoarsen.expand12to48 20 (T784G4.Stage2.HatCoarsen.masks12to48 20) (sliceFine12 (2 * posC) 1048576)) =
          word (2 ^ 48) 524288 (fun c => T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 (posC + c)) := by
        rw [mkHatEvenMask2T_eq 48 19 (by norm_num), mkHatEvenMask_eq_rep, mkHatMasks_eq_mkMasks, hraw48]
        have h19 : (2 ^ 19 : ℕ) = 524288 := by norm_num
        have h20 : 2 * (2 ^ 19 : ℕ) = 1048576 := by norm_num
        have hs := (T784G4.Stage2.HatCoarsen.hat2Word_chunk_sound 48 19 (2 ^ 19) posC (by norm_num) (le_refl _)
          T784G4.Stage1.splitMap.h1 _ _ hprev (by
            rw [hprev]; split_ifs
            · norm_num
            · exact (hsm_lt _).trans (by norm_num))
          (fun i _ => (hsm_lt _).trans (by norm_num))
          (fun c _ => hhat2_lt _)
          (Eq.trans (congrArg (fun m => word (2 ^ 48) m _) h20.symm) (mc_word_eq_hc _ _ _))).1
        rw [← mc_word_eq_hc] at hs
        conv_rhs at hs => rw [h19]
        exact hs
      have hcat : Nat.lor acc (Nat.shiftLeft (word (2 ^ 48) 524288 (fun c => T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 (posC + c)))
            (48 * (k * 524288))) =
          word (2 ^ 48) ((k + 1) * 524288) (fun c => T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 (offC + c)) := by
        rw [hacc, show 48 * (k * 524288) = Nat.mul 48 (k * 524288) from rfl,
          lor_shift_word_concat 48 (k * 524288) 524288 _ _ (fun c _ => hhat2_lt _)]
        rw [show k * 524288 + 524288 = (k + 1) * 524288 by ring]
        apply word_congr; intro c _
        split_ifs with h
        · rfl
        · exact congrArg (T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1) (by dsimp [posC]; omega)
      rw [hblk, show Nat.add (2 * posC) 1048576 = 2 * (offC + (k + 1) * 524288) by change 2 * (offC + k * 524288) + 1048576 = _; ring,
        show Nat.add (48 * (k * 524288)) 25165824 = 48 * ((k + 1) * 524288) by change 48 * (k * 524288) + 25165824 = _; ring]
      have hres := ih offC _ (k + 1) hcat
      rw [show k + (r + 1) = k + 1 + r by omega]
      exact hres
  unfold c2h1_chunk48
  dsimp only
  have h0 := haux 20 (cIdx * L2h) 0 0 (by rw [zero_mul]; rfl)
  rw [show Nat.mul (Nat.mul 2 L2h) cIdx = 2 * (cIdx * L2h + 0 * 524288) by change 2 * L2h * cIdx = _; ring,
    show (0 : ℕ) = 48 * (0 * 524288) by rfl]
  rw [h0]
  rw [land_word_trunc 48 ((0 + 20) * 524288) L2h (by decide) _ (fun c _ => hhat2_lt _)]
  apply word_congr; intro c _; exact (hat2_eq_hat2Fn _ _).symm

theorem c4h1_hblk_sound (posC : ℕ)
    (hsm_lt : ∀ i, T784G4.Stage1.splitMap.h1 i < 2 ^ 12)
    (hhat2_lt : ∀ c, T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 c < 2 ^ 60)
    (hhat4_lt : ∀ c, T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 c < 2 ^ 60) :
    let prev1 := if Nat.beq (4 * posC) 0 then 0 else sliceFine12 (Nat.sub (4 * posC) 1) 1
    let prev2 := if Nat.beq (4 * posC) 0 then 0 else
      Nat.add (Nat.add (sliceFine12 (Nat.sub (4 * posC) 3) 1)
        (Nat.shiftLeft (sliceFine12 (Nat.sub (4 * posC) 2) 1) 1)) prev1
    T784G4.Stage2.HatCoarsen.hat4Word 60 18 (mkHatEvenMask2T 60 19) (T784G4.Stage2.HatCoarsen.mkHatMasks 60 19)
      (mkHatEvenMask2T 60 18) (T784G4.Stage2.HatCoarsen.mkHatMasks 60 18) prev1 prev2
      (T784G4.Stage2.HatCoarsen.expand12to60 20 (T784G4.Stage2.HatCoarsen.masks12to60 20) (sliceFine12 (4 * posC) 1048576)) =
    word (2 ^ 60) 262144 (fun c => T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 (posC + c)) := by
  intro prev1 prev2
  have hraw12 : sliceFine12 (4 * posC) 1048576 =
      word (2 ^ 12) 1048576 (fun i => T784G4.Stage1.splitMap.h1 (4 * posC + i)) :=
    sliceFine12_word (4 * posC) 1048576 (by decide)
  have hraw60 : T784G4.Stage2.HatCoarsen.expand12to60 20 (T784G4.Stage2.HatCoarsen.masks12to60 20) (sliceFine12 (4 * posC) 1048576) =
      word (2 ^ 60) 1048576 (fun i => T784G4.Stage1.splitMap.h1 (4 * posC + i)) := by
    rw [hraw12, mc_word_eq_hc]
    have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
    have hs := T784G4.Stage2.HatCoarsen.expand12to60_sound 20
      (fun i => T784G4.Stage1.splitMap.h1 (4 * posC + i)) (fun i _ => hsm_lt _)
    rw [h20, ← mc_word_eq_hc] at hs
    rw [← mc_word_eq_hc]
    exact hs
  have hprev1 : prev1 =
      if posC = 0 then 0 else T784G4.Stage1.splitMap.h1 (4 * posC - 1) := by
    dsimp [prev1]
    by_cases hp0 : posC = 0
    · rw [hp0]; simp
    · have hne : Nat.beq (4 * posC) 0 = false := nat_beq_false (by omega)
      rw [hne, ite_eq_right hp0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sliceFine12_word (4 * posC - 1) 1 (by decide)]; simp [word, T784G4.Stage2.MulCert.word]
  have hprev2 : prev2 =
      if posC = 0 then 0 else T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 (2 * posC - 1) := by
    dsimp [prev2, prev1]
    by_cases hp0 : posC = 0
    · rw [hp0]; simp
    · have hne : Nat.beq (4 * posC) 0 = false := nat_beq_false (by omega)
      rw [hne, ite_eq_right hp0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sliceFine12_word (4 * posC - 3) 1 (by decide),
        sliceFine12_word (4 * posC - 2) 1 (by decide),
        sliceFine12_word (4 * posC - 1) 1 (by decide)]
      simp only [word, T784G4.Stage2.MulCert.word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.add_zero]
      unfold T784G4.Stage2.HatCoarsen.hat2Fn
      rw [ite_eq_right (by omega : ¬ (2 * posC - 1 = 0))]
      change T784G4.Stage1.splitMap.h1 (4 * posC - 3) +
          (T784G4.Stage1.splitMap.h1 (4 * posC - 2) <<< 1) +
          T784G4.Stage1.splitMap.h1 (4 * posC - 1) = _
      rw [Nat.shiftLeft_eq,
        show 2 * (2 * posC - 1) + 1 = 4 * posC - 1 by omega,
        show 2 * (2 * posC - 1) - 1 = 4 * posC - 3 by omega,
        show 2 * (2 * posC - 1) = 4 * posC - 2 by omega]
      ring
  rw [mkHatEvenMask2T_eq 60 19 (by norm_num), mkHatEvenMask2T_eq 60 18 (by norm_num),
    mkHatEvenMask_eq_rep, mkHatEvenMask_eq_rep, mkHatMasks_eq_mkMasks, mkHatMasks_eq_mkMasks, hraw60]
  have h18 : (2 ^ 18 : ℕ) = 262144 := by norm_num
  have h19 : 2 * (2 ^ 18 : ℕ) = 2 ^ 19 := by norm_num
  have h20 : 4 * (2 ^ 18 : ℕ) = 1048576 := by norm_num
  have hs := (T784G4.Stage2.HatCoarsen.hat4Word_chunk_sound 60 18 (2 ^ 18) posC (by norm_num) (le_refl _)
    T784G4.Stage1.splitMap.h1 prev1 prev2 _ hprev1 hprev2
    (by rw [hprev1]; split_ifs
        · norm_num
        · exact (hsm_lt _).trans (by norm_num))
    (by rw [hprev2]; split_ifs
        · norm_num
        · exact hhat2_lt _)
    (fun i _ => (hsm_lt _).trans (by norm_num))
    (fun j _ => hhat2_lt _) (fun c _ => hhat4_lt _)
    (Eq.trans (congrArg (fun m => word (2 ^ 60) m _) h20.symm) (mc_word_eq_hc _ _ _))).1
  rw [h19, show (18 + 1 : ℕ) = 19 by rfl, ← mc_word_eq_hc] at hs
  conv_rhs at hs => rw [h18]
  exact hs

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem packWin16Aux_sound (wSrc wDst pShift : ℕ) (isCeil : Bool)
    (ms : List ℕ) (addM maskLo maskHi topM : ℕ)
    (nBlks : ℕ) (fExt qExt : ℕ → ℕ)
    (hfExt : ∀ i, fExt i < 2 ^ wSrc)
    (hstep : ∀ (g : ℕ → ℕ), (∀ j < 65536, g j < 2 ^ wSrc) →
      (packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM (word (2 ^ wSrc) 65536 g)).1 = true →
      (packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM (word (2 ^ wSrc) 65536 g)).2 =
        word (2 ^ wDst) 65536 (fun j =>
          if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift) ∧
      ∀ j < 65536,
        (if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift) < 2 ^ wDst)
    (hqDef : ∀ i, qExt i =
      if pShift = 0 then fExt i else if isCeil then (fExt i + (2 ^ pShift - 1)) / 2 ^ pShift else fExt i / 2 ^ pShift) :
    ∀ (rem k : ℕ) (okAcc : Bool) (acc : ℕ),
      k + rem = nBlks →
      (∀ i < k * 65536, qExt i < 2 ^ wDst) →
      acc = word (2 ^ wDst) (k * 65536) qExt →
      (packWin16Aux wSrc wDst pShift isCeil ms addM maskLo maskHi topM
        (onesMask (Nat.mul wSrc 65536)) (Nat.mul wSrc 65536) (Nat.mul wDst 65536)
        rem (word (2 ^ wSrc) (rem * 65536) (fun j => fExt (k * 65536 + j))) (wDst * (k * 65536)) okAcc acc).1 = true →
      (∀ i < nBlks * 65536, qExt i < 2 ^ wDst) ∧
      (packWin16Aux wSrc wDst pShift isCeil ms addM maskLo maskHi topM
        (onesMask (Nat.mul wSrc 65536)) (Nat.mul wSrc 65536) (Nat.mul wDst 65536)
        rem (word (2 ^ wSrc) (rem * 65536) (fun j => fExt (k * 65536 + j))) (wDst * (k * 65536)) okAcc acc).2 =
        word (2 ^ wDst) (nBlks * 65536) qExt := by
  intro rem
  induction rem with
  | zero =>
    intro k okAcc acc hk hqlt hacc _
    have hk' : k = nBlks := by omega
    subst hk'
    exact ⟨hqlt, hacc⟩
  | succ r ih =>
    intro k okAcc acc hk hqlt hacc hrok
    unfold packWin16Aux at hrok ⊢
    dsimp only at hrok ⊢
    have hslice : Nat.land (word (2 ^ wSrc) ((r + 1) * 65536) (fun j => fExt (k * 65536 + j)))
          (onesMask (Nat.mul wSrc 65536)) =
        word (2 ^ wSrc) 65536 (fun j => fExt (k * 65536 + j)) :=
      land_word_trunc wSrc ((r + 1) * 65536) 65536 (by omega) _ (fun _ _ => hfExt _)
    have hdrop : Nat.shiftRight (word (2 ^ wSrc) ((r + 1) * 65536) (fun j => fExt (k * 65536 + j)))
          (Nat.mul wSrc 65536) =
        word (2 ^ wSrc) (r * 65536) (fun j => fExt ((k + 1) * 65536 + j)) := by
      rw [show (r + 1) * 65536 = 65536 + r * 65536 by ring,
        shiftRight_word_drop wSrc 65536 (r * 65536) _ (fun _ _ => hfExt _)]
      apply word_congr; intro j _; exact congrArg fExt (by ring)
    have hbok : (packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM
        (word (2 ^ wSrc) 65536 (fun j => fExt (k * 65536 + j)))).1 = true := by
      by_contra hbf
      have hbf' : _ = false := Bool.eq_false_iff.mpr hbf
      rw [hslice, hbf', Bool.and_false] at hrok
      rw [packWin16Aux_ok_false] at hrok
      exact Bool.noConfusion hrok
    have hb := hstep (fun j => fExt (k * 65536 + j)) (fun _ _ => hfExt _) hbok
    have hbq : word (2 ^ wDst) 65536 (fun j =>
          if pShift = 0 then fExt (k * 65536 + j)
          else if isCeil then (fExt (k * 65536 + j) + (2 ^ pShift - 1)) / 2 ^ pShift
          else fExt (k * 65536 + j) / 2 ^ pShift) =
        word (2 ^ wDst) 65536 (fun j => qExt (k * 65536 + j)) :=
      word_congr (2 ^ wDst) 65536 (fun j _ => (hqDef (k * 65536 + j)).symm)
    have hb1 : (packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM
          (word (2 ^ wSrc) 65536 (fun j => fExt (k * 65536 + j)))).2 =
        word (2 ^ wDst) 65536 (fun j => qExt (k * 65536 + j)) :=
      hb.1.trans hbq
    rw [hslice, hdrop, hb1] at hrok ⊢
    have hcat : Nat.lor acc (Nat.shiftLeft (word (2 ^ wDst) 65536 (fun j => qExt (k * 65536 + j))) (wDst * (k * 65536))) =
        word (2 ^ wDst) ((k + 1) * 65536) qExt := by
      rw [hacc, show wDst * (k * 65536) = Nat.mul wDst (k * 65536) from rfl,
        lor_shift_word_concat wDst (k * 65536) 65536 _ _ hqlt,
        show k * 65536 + 65536 = (k + 1) * 65536 by ring]
      apply word_congr; intro i _; split_ifs with h
      · rfl
      · exact congrArg qExt (by omega)
    have hqlt' : ∀ i < (k + 1) * 65536, qExt i < 2 ^ wDst := by
      intro i hi
      by_cases h1 : i < k * 65536
      · exact hqlt i h1
      · have := hb.2 (i - k * 65536) (by omega)
        rw [show k * 65536 + (i - k * 65536) = i by omega] at this
        rw [hqDef i]
        exact this
    rw [hcat, show Nat.add (wDst * (k * 65536)) (Nat.mul wDst 65536) = wDst * ((k + 1) * 65536) by
      change wDst * (k * 65536) + wDst * 65536 = _; ring] at hrok ⊢
    exact ih (k + 1) _ _ (by omega) hqlt' rfl hrok

theorem packBlk16_rep2T_sound (wSrc wDst pShift : ℕ) (isCeil : Bool)
    (hwD : 0 < wDst) (hwSD : wDst ≤ wSrc) (hp : pShift < wSrc)
    (g : ℕ → ℕ) (hg : ∀ j < 65536, g j < 2 ^ wSrc) :
    (packBlk16 wSrc wDst pShift isCeil (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
      (if Nat.beq pShift 0 then 0 else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
      (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
      (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
      (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
      (word (2 ^ wSrc) 65536 g)).1 = true →
    (packBlk16 wSrc wDst pShift isCeil (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
      (if Nat.beq pShift 0 then 0 else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
      (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
      (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
      (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
      (word (2 ^ wSrc) 65536 g)).2 = word (2 ^ wDst) 65536 (fun j =>
      if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift) ∧
    ∀ j < 65536,
      (if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift) < 2 ^ wDst := by
  rcases packWin16_masks wSrc wDst pShift hwD hwSD hp with ⟨haddM, hmaskLo, hmaskHi, htopM⟩
  rw [haddM, hmaskLo, hmaskHi, htopM]
  exact packBlk16_sound wSrc wDst pShift isCeil hwD hwSD hp g hg

theorem packWin16_word (wSrc wDst pShift : ℕ) (isCeil : Bool) (nLanes N : ℕ)
    (hwD : 0 < wDst) (hwSD : wDst ≤ wSrc) (hp : pShift < wSrc)
    (hN_le : N ≤ ((nLanes + 65535) / 65536) * 65536)
    (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ wSrc)
    (X : ℕ) (hX : X = word (2 ^ wSrc) N f)
    (hok : (packWin16 wSrc wDst pShift isCeil nLanes X).1 = true) :
    let fExt : ℕ → ℕ := fun i => if i < N then f i else 0
    let qExt : ℕ → ℕ := fun i =>
      if pShift = 0 then fExt i else if isCeil then (fExt i + (2 ^ pShift - 1)) / 2 ^ pShift else fExt i / 2 ^ pShift
    (packWin16 wSrc wDst pShift isCeil nLanes X).2 = word (2 ^ wDst) nLanes qExt ∧
      ∀ j < nLanes, qExt j < 2 ^ wDst := by
  intro fExt qExt
  set nBlks := Nat.shiftRight (Nat.add nLanes 65535) 16
  have hnBlks_ge : nLanes ≤ nBlks * 65536 := by
    dsimp [nBlks]; rw [Nat.shiftRight_eq_div_pow]; change nLanes ≤ ((nLanes + 65535) / 65536) * 65536; omega
  have hN_blk : N ≤ nBlks * 65536 := by
    dsimp [nBlks]; rw [Nat.shiftRight_eq_div_pow]; exact hN_le
  have hfExt : ∀ i, fExt i < 2 ^ wSrc := fun i => by
    dsimp [fExt]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos wSrc
  have hXext : X = word (2 ^ wSrc) (nBlks * 65536) fExt := by
    rw [hX]
    have hsp := word_split (2 ^ wSrc) N (nBlks * 65536 - N) fExt
    rw [show N + (nBlks * 65536 - N) = nBlks * 65536 by omega] at hsp
    rw [hsp]
    have hz : word (2 ^ wSrc) (nBlks * 65536 - N) (fun j => fExt (N + j)) = 0 :=
      word_zero _ _ (fun j _ => by dsimp [fExt]; simp [show ¬ (N + j < N) by omega])
    rw [hz, mul_zero, add_zero]
    apply word_congr; intro i hi; simp [fExt, hi]
  have hfst : ∀ (a : Bool) (b : ℕ), (a, b).1 = a := fun _ _ => rfl
  have hsnd : ∀ (a : Bool) (b : ℕ), (a, b).2 = b := fun _ _ => rfl
  rw [packWin16_eq_pair, hfst] at hok
  rw [packWin16_eq_pair, hsnd]
  have hnB : Nat.shiftRight (Nat.add nLanes 65535) 16 = nBlks := rfl
  rw [hXext, hnB] at hok ⊢
  have h0f : (fun j => fExt (0 * 65536 + j)) = fExt := by funext j; simp only [zero_mul, zero_add]
  have h0s : wDst * (0 * 65536) = 0 := by ring
  have hres := packWin16Aux_sound wSrc wDst pShift isCeil
    (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
    (if Nat.beq pShift 0 then 0 else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
    (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
    (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
    (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
    nBlks fExt qExt hfExt (packBlk16_rep2T_sound wSrc wDst pShift isCeil hwD hwSD hp) (fun _ => rfl)
    nBlks 0 true 0 (Nat.zero_add nBlks) (fun i hi => absurd hi (by rw [zero_mul]; exact Nat.not_lt_zero i))
    (by rw [zero_mul]; rfl)
    (by rw [h0f, h0s]; exact hok)
  rw [h0f, h0s] at hres
  refine ⟨?_, fun j hj => hres.1 j (lt_of_lt_of_le hj hnBlks_ge)⟩
  rw [hres.2]
  exact land_word_trunc wDst (nBlks * 65536) nLanes hnBlks_ge qExt hres.1

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section PenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarWDown_le (s w idxBase win : ℕ) (hw36 : w ≤ 36) :
    ∀ (cs : List ℕ) (startPos : ℕ),
      scalarWDown s w idxBase startPos win cs ≤ cs.sum * 2 ^ 36 := by
  intro cs
  induction cs with
  | nil => intro _; simp [scalarWDown]
  | cons c rest ih =>
    intro startPos
    simp only [scalarWDown, List.sum_cons]
    have hrf : readFineAt s w idxBase startPos win ≤ 2 ^ 36 :=
      ((readFineAt_lt s w idxBase startPos win).trans_le (Nat.pow_le_pow_right (by norm_num) hw36)).le
    have h1 : c * readFineAt s w idxBase startPos win ≤ c * 2 ^ 36 := Nat.mul_le_mul_left c hrf
    have h2 := ih (startPos - 1)
    change c * readFineAt s w idxBase startPos win + scalarWDown s w idxBase (startPos - 1) win rest ≤ _
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2

end PenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section TelePrep
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem prev5Fine_sound (w idxBase U0 win : ℕ) (hw : w ≤ 36)
    (hge : idxBase + 5 ≤ U0) (hU0 : U0 ≤ 137390000) :
    let p := prev5Fine w (U0 - idxBase) U0 win
    p.1 = word (2 ^ 96) 5 (fun i => readFineAt 1 w idxBase (U0 - 5 + i) win) ∧
    p.2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 1 w idxBase (U0 - 5 + i) win) := by
  have hlt : ∀ j, getLaneW w j win < 2 ^ 36 := fun j => by
    rw [getLaneW_eq_lane]; exact (lane_lt_pow w j win).trans_le (Nat.pow_le_pow_right (by norm_num) hw)
  have hmlt : ∀ p j, p ≤ 137390000 → p * getLaneW w j win < 2 ^ 96 := fun p j hp => by
    have hj := hlt j
    calc p * getLaneW w j win ≤ 137390000 * 2 ^ 36 := Nat.mul_le_mul hp (le_of_lt hj)
      _ < 2 ^ 96 := by norm_num
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold prev5Fine; dsimp only; simp only [hsub_n, hmul_n]
  constructor
  · rw [pack5_96_word _ _ _ _ _ ((hlt _).trans (by norm_num)) ((hlt _).trans (by norm_num))
      ((hlt _).trans (by norm_num)) ((hlt _).trans (by norm_num))]
    apply word_congr; intro i hi
    rw [readFineAt_of_div 1 w idxBase (U0 - 5 + i) win (Or.inl rfl) (by omega) (by omega), Nat.div_one]
    interval_cases i <;> simp only [getLaneW_eq_lane] <;> (apply congrArg (fun k => lane w k win); omega)
  · rw [pack5_96_word _ _ _ _ _ (hmlt _ _ (by omega)) (hmlt _ _ (by omega)) (hmlt _ _ (by omega))
      (hmlt _ _ (by omega))]
    apply word_congr; intro i hi
    rw [readFineAt_of_div 1 w idxBase (U0 - 5 + i) win (Or.inl rfl) (by omega) (by omega), Nat.div_one]
    interval_cases i <;> simp only [getLaneW_eq_lane] <;> (apply congrArg₂ (· * ·); omega; apply congrArg (fun k => lane w k win); omega)

theorem prev5S2_sound (idxBase U0 win : ℕ) (hdiv2 : U0 % 2 = 0) (hb2 : idxBase % 2 = 0)
    (h5 : 5 ≤ U0) (hge : idxBase + 4 ≤ U0) (hU0 : U0 ≤ 137390000) :
    let p := prev5S2 ((U0 - idxBase) / 2) U0 win
    p.1 = word (2 ^ 96) 5 (fun i => readFineAt 2 36 idxBase (U0 - 5 + i) win) ∧
    p.2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 2 36 idxBase (U0 - 5 + i) win) := by
  have hlt : ∀ j, getLaneW 36 j win < 2 ^ 36 := fun j => by rw [getLaneW_eq_lane]; exact lane_lt_pow 36 j win
  have hmlt : ∀ p j, p ≤ 137390000 → p * getLaneW 36 j win < 2 ^ 96 := fun p j hp => by
    have hj := hlt j
    calc p * getLaneW 36 j win ≤ 137390000 * 2 ^ 36 := Nat.mul_le_mul hp (le_of_lt hj)
      _ < 2 ^ 96 := by norm_num
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hq1 : (U0 - idxBase) / 2 = U0 / 2 - idxBase / 2 := by
    rw [show U0 - idxBase = 2 * (U0 / 2 - idxBase / 2) by omega, Nat.mul_div_right _ (by norm_num)]
  have hq2 : (U0 - 5 + 1 - idxBase) / 2 = U0 / 2 - idxBase / 2 - 2 := by
    rw [show U0 - 5 + 1 - idxBase = 2 * (U0 / 2 - idxBase / 2 - 2) by omega, Nat.mul_div_right _ (by norm_num)]
  have hq4 : (U0 - 5 + 3 - idxBase) / 2 = U0 / 2 - idxBase / 2 - 1 := by
    rw [show U0 - 5 + 3 - idxBase = 2 * (U0 / 2 - idxBase / 2 - 1) by omega, Nat.mul_div_right _ (by norm_num)]
  unfold prev5S2; dsimp only; simp only [hsub_n, hmul_n]
  constructor
  · rw [pack5_96_word _ _ _ _ _ (by norm_num) ((hlt _).trans (by norm_num)) (by norm_num) ((hlt _).trans (by norm_num))]
    apply word_congr; intro i hi
    interval_cases i
    · exact (readFineAt_of_not_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega)).symm
    · rw [readFineAt_of_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega) (by omega)]
      simp only [getLaneW_eq_lane]; rw [hq1, hq2]
    · exact (readFineAt_of_not_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega)).symm
    · rw [readFineAt_of_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega) (by omega)]
      simp only [getLaneW_eq_lane]; rw [hq1, hq4]
    · exact (readFineAt_of_not_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega)).symm
  · rw [pack5_96_word _ _ _ _ _ (by norm_num) (hmlt _ _ (by omega)) (by norm_num) (hmlt _ _ (by omega))]
    apply word_congr; intro i hi
    interval_cases i
    · rw [readFineAt_of_not_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega)]; simp
    · rw [readFineAt_of_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega) (by omega)]
      simp only [getLaneW_eq_lane]; rw [hq1, hq2]; apply congrArg₂ (· * ·); omega; apply congrArg (fun k => lane 36 k win); omega
    · rw [readFineAt_of_not_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega)]; simp
    · rw [readFineAt_of_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega) (by omega)]
      simp only [getLaneW_eq_lane]; rw [hq1, hq4]; apply congrArg₂ (· * ·); omega; apply congrArg (fun k => lane 36 k win); omega
    · rw [readFineAt_of_not_div 2 36 idxBase _ win (Or.inr (Or.inl rfl)) (by omega)]; simp

theorem prev5S4_sound (w idxBase U0 win : ℕ) (hw : w ≤ 36) (hdiv4 : U0 % 4 = 0) (hb4 : idxBase % 4 = 0)
    (h5 : 5 ≤ U0) (hge : idxBase + 4 ≤ U0) (hU0 : U0 ≤ 137390000) :
    let p := prev5S4 w ((U0 - idxBase) / 4) U0 win
    p.1 = word (2 ^ 96) 5 (fun i => readFineAt 4 w idxBase (U0 - 5 + i) win) ∧
    p.2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 4 w idxBase (U0 - 5 + i) win) := by
  have hlt : ∀ j, getLaneW w j win < 2 ^ 36 := fun j => by
    rw [getLaneW_eq_lane]; exact (lane_lt_pow w j win).trans_le (Nat.pow_le_pow_right (by norm_num) hw)
  have hmlt : ∀ p j, p ≤ 137390000 → p * getLaneW w j win < 2 ^ 96 := fun p j hp => by
    have hj := hlt j
    calc p * getLaneW w j win ≤ 137390000 * 2 ^ 36 := Nat.mul_le_mul hp (le_of_lt hj)
      _ < 2 ^ 96 := by norm_num
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hq1 : (U0 - idxBase) / 4 = U0 / 4 - idxBase / 4 := by
    rw [show U0 - idxBase = 4 * (U0 / 4 - idxBase / 4) by omega, Nat.mul_div_right _ (by norm_num)]
  have hq2 : (U0 - 5 + 1 - idxBase) / 4 = U0 / 4 - idxBase / 4 - 1 := by
    rw [show U0 - 5 + 1 - idxBase = 4 * (U0 / 4 - idxBase / 4 - 1) by omega, Nat.mul_div_right _ (by norm_num)]
  unfold prev5S4; dsimp only; simp only [hsub_n, hmul_n]
  constructor
  · rw [pack5_96_word _ _ _ _ _ (by norm_num) ((hlt _).trans (by norm_num)) (by norm_num) (by norm_num)]
    apply word_congr; intro i hi
    interval_cases i
    · exact (readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)).symm
    · rw [readFineAt_of_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega) (by omega)]
      simp only [getLaneW_eq_lane]; rw [hq1, hq2]
    · exact (readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)).symm
    · exact (readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)).symm
    · exact (readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)).symm
  · rw [pack5_96_word _ _ _ _ _ (by norm_num) (hmlt _ _ (by omega)) (by norm_num) (by norm_num)]
    apply word_congr; intro i hi
    interval_cases i
    · rw [readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)]; simp
    · rw [readFineAt_of_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega) (by omega)]
      simp only [getLaneW_eq_lane]; rw [hq1, hq2]; apply congrArg₂ (· * ·); omega; apply congrArg (fun k => lane w k win); omega
    · rw [readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)]; simp
    · rw [readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)]; simp
    · rw [readFineAt_of_not_div 4 w idxBase _ win (Or.inr (Or.inr rfl)) (by omega)]; simp

end TelePrep
end T784G4.Stage2
namespace T784G4.Stage2
section TelePrepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarPenAt_lt94 (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (pos : ℕ) (hpos : pos ≤ 137390000) :
    scalarPenAt b1 b2 b4 pos < 2 ^ 94 := by
  have hsum_le : ∀ s w idxBase len U win, w ≤ 36 → scalarSumLen s w idxBase len U win ≤ len * 2 ^ 36 := by
    intro s w idxBase len U win hw
    rw [scalarSumLen_eq_sum]
    calc ∑ d ∈ range len, readFineAt s w idxBase (U - d) win
        ≤ ∑ _d ∈ range len, 2 ^ 36 := Finset.sum_le_sum fun d _ =>
            ((readFineAt_lt s w idxBase _ win).trans_le (Nat.pow_le_pow_right (by norm_num) hw)).le
      _ = len * 2 ^ 36 := by simp
  have hterm : ∀ (qC sh dm q : ℕ), qC ≤ 560 → dm ≤ 800 * 2 ^ 36 + 160 → q ≤ 96 * 2 ^ 36 → sh ≤ 16 →
      (pos * dm + qC * q + (2 ^ sh - 1)) / 2 ^ sh < 2 ^ 88 := by
    intro qC sh dm q hqC hdm hq hsh
    have h1 : pos * dm ≤ 137390000 * (800 * 2 ^ 36 + 160) := Nat.mul_le_mul hpos hdm
    have h3 : qC * q ≤ 560 * (96 * 2 ^ 36) := Nat.mul_le_mul hqC hq
    have h4 : 2 ^ sh ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hsh
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  have hshr : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => by
    change a >>> b = a / 2 ^ b; exact Nat.shiftRight_eq_div_pow a b
  have hshl1 : ∀ b : ℕ, Nat.shiftLeft 1 b = 2 ^ b := fun b => by
    change 1 <<< b = 2 ^ b; exact Nat.one_shiftLeft b
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hadd_n : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold scalarPenAt; dsimp only
  simp only [hshr, hshl1, hsub_n, hmul_n, hadd_n]
  have h2 := hterm 35 8 (scalarWDown 1 32 (jMin - 48) (pos + 1 - 6) b1.w2 [3, 44])
    (scalarSumLen 1 32 (jMin - 48) 48 (pos + 36) b1.w2 + scalarSumLen 1 32 (jMin - 48) 48 pos b1.w2)
    (by norm_num) ((scalarWDown_le 1 32 (jMin - 48) b1.w2 (by omega) [3, 44] _).trans (by norm_num))
    (by have := hsum_le 1 32 (jMin - 48) 48 (pos + 36) b1.w2 (by omega); have := hsum_le 1 32 (jMin - 48) 48 pos b1.w2 (by omega); omega) (by norm_num)
  have h3 := hterm 0 12 (scalarWDown 1 36 (jMin - 48) (pos + (1 - 1)) b1.w3 [43, 5] + 0) 0 (by norm_num)
    (by have := scalarWDown_le 1 36 (jMin - 48) b1.w3 (by omega) [43, 5] (pos + (1 - 1)); simp only [List.sum_cons, List.sum_nil] at this; omega)
    (by norm_num) (by norm_num)
  have h4 := hterm 140 12 (scalarWDown 2 36 (jMin - 48) (pos + 2 - 6) b2.w4 [6, 48, 79, 37])
    (scalarSumLen 2 36 (jMin - 48) 48 (pos + 36) b2.w4 + scalarSumLen 2 36 (jMin - 48) 48 pos b2.w4)
    (by norm_num) ((scalarWDown_le 2 36 (jMin - 48) b2.w4 (by omega) [6, 48, 79, 37] _).trans (by norm_num))
    (by have := hsum_le 2 36 (jMin - 48) 48 (pos + 36) b2.w4 (by omega); have := hsum_le 2 36 (jMin - 48) 48 pos b2.w4 (by omega); omega) (by norm_num)
  have h5 := hterm 0 13 (scalarWDown 2 36 (jMin - 48) (pos + (2 - 1)) b2.w5 [36, 78, 49, 7] + 84) 0 (by norm_num)
    (by have := scalarWDown_le 2 36 (jMin - 48) b2.w5 (by omega) [36, 78, 49, 7] (pos + (2 - 1)); simp only [List.sum_cons, List.sum_nil] at this; omega)
    (by norm_num) (by norm_num)
  have h6 := hterm 560 14 (scalarWDown 4 36 (jMin - 48) (pos + 4 - 6) b4.w6 [8, 48, 88, 128, 153, 113, 73, 33])
    (scalarSumLen 4 36 (jMin - 48) 48 (pos + 36) b4.w6 + scalarSumLen 4 36 (jMin - 48) 48 pos b4.w6)
    (by norm_num) ((scalarWDown_le 4 36 (jMin - 48) b4.w6 (by omega) [8, 48, 88, 128, 153, 113, 73, 33] _).trans (by norm_num))
    (by have := hsum_le 4 36 (jMin - 48) 48 (pos + 36) b4.w6 (by omega); have := hsum_le 4 36 (jMin - 48) 48 pos b4.w6 (by omega); omega) (by norm_num)
  have h7 := hterm 0 16 (scalarWDown 4 32 (jMin - 48) (pos + (4 - 1)) b4.w7 [32, 72, 112, 152, 129, 89, 49, 9] + 160) 0 (by norm_num)
    (by have := scalarWDown_le 4 32 (jMin - 48) b4.w7 (by omega) [32, 72, 112, 152, 129, 89, 49, 9] (pos + (4 - 1)); simp only [List.sum_cons, List.sum_nil] at this; omega)
    (by norm_num) (by norm_num)
  have h8 := hterm 560 16 (scalarWDown 4 32 136052736 (pos + 4 - 6) b4.w8 [10, 49, 88, 127, 146, 107, 69, 30])
    (scalarSumLen 4 32 136052736 48 (pos + 36) b4.w8 + scalarSumLen 4 32 136052736 48 pos b4.w8)
    (by norm_num) ((scalarWDown_le 4 32 136052736 b4.w8 (by omega) [10, 49, 88, 127, 146, 107, 69, 30] _).trans (by norm_num))
    (by have := hsum_le 4 32 136052736 48 (pos + 36) b4.w8 (by omega); have := hsum_le 4 32 136052736 48 pos b4.w8 (by omega); omega) (by norm_num)
  simp only [Nat.zero_mul, Nat.add_zero] at h3 h5 h7 ⊢
  omega

end TelePrepA
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA1
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem blk_prev5_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) (hb : b < nStreamBlks) :
    let r0 := Nat.mul 65536 b
    let U0 := Nat.add jMin r0
    let idx1 := Nat.add r0 48
    let c2 := Nat.add (Nat.shiftRight r0 1) 24
    let c4 := Nat.add (Nat.shiftRight r0 2) 12
    ((prev5Fine 32 idx1 U0 b1.w2).1 = word (2 ^ 96) 5 (fun i => readFineAt 1 32 (jMin - 48) (U0 - 5 + i) b1.w2) ∧
     (prev5Fine 32 idx1 U0 b1.w2).2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 1 32 (jMin - 48) (U0 - 5 + i) b1.w2)) ∧
    ((prev5Fine 36 idx1 U0 b1.w3).1 = word (2 ^ 96) 5 (fun i => readFineAt 1 36 (jMin - 48) (U0 - 5 + i) b1.w3) ∧
     (prev5Fine 36 idx1 U0 b1.w3).2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 1 36 (jMin - 48) (U0 - 5 + i) b1.w3)) ∧
    ((prev5S2 c2 U0 b2.w4).1 = word (2 ^ 96) 5 (fun i => readFineAt 2 36 (jMin - 48) (U0 - 5 + i) b2.w4) ∧
     (prev5S2 c2 U0 b2.w4).2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 2 36 (jMin - 48) (U0 - 5 + i) b2.w4)) ∧
    ((prev5S2 c2 U0 b2.w5).1 = word (2 ^ 96) 5 (fun i => readFineAt 2 36 (jMin - 48) (U0 - 5 + i) b2.w5) ∧
     (prev5S2 c2 U0 b2.w5).2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 2 36 (jMin - 48) (U0 - 5 + i) b2.w5)) ∧
    ((prev5S4 36 c4 U0 b4.w6).1 = word (2 ^ 96) 5 (fun i => readFineAt 4 36 (jMin - 48) (U0 - 5 + i) b4.w6) ∧
     (prev5S4 36 c4 U0 b4.w6).2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 4 36 (jMin - 48) (U0 - 5 + i) b4.w6)) ∧
    ((prev5S4 32 c4 U0 b4.w7).1 = word (2 ^ 96) 5 (fun i => readFineAt 4 32 (jMin - 48) (U0 - 5 + i) b4.w7) ∧
     (prev5S4 32 c4 U0 b4.w7).2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 4 32 (jMin - 48) (U0 - 5 + i) b4.w7)) ∧
    (let p8 := if Nat.ble 136052740 U0 then prev5S4 32 (Nat.shiftRight (Nat.sub U0 136052736) 2) U0 b4.w8 else (0, 0)
     p8.1 = word (2 ^ 96) 5 (fun i => readFineAt 4 32 136052736 (U0 - 5 + i) b4.w8) ∧
     p8.2 = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * readFineAt 4 32 136052736 (U0 - 5 + i) b4.w8)) := by
  intro r0 U0 idx1 c2 c4
  have hj4 : jMin % 4 = 0 := by decide
  have hj48 : 48 ≤ jMin := by decide
  have hU0_hi : U0 + 65536 ≤ 137390000 := by change jMin + 65536 * b + 65536 ≤ 137390000; exact blk_U0_hi b hb
  have hU0_5 : 5 ≤ U0 := by change 5 ≤ jMin + 65536 * b; omega
  have hU0_div4 : U0 % 4 = 0 := by change (jMin + 65536 * b) % 4 = 0; omega
  have hb4 : (jMin - 48) % 4 = 0 := by decide
  have hidx1 : idx1 = U0 - (jMin - 48) := by change 65536 * b + 48 = jMin + 65536 * b - (jMin - 48); omega
  have hc2 : c2 = (U0 - (jMin - 48)) / 2 := by
    change (65536 * b) >>> 1 + 24 = (jMin + 65536 * b - (jMin - 48)) / 2; rw [Nat.shiftRight_eq_div_pow]; omega
  have hc4 : c4 = (U0 - (jMin - 48)) / 4 := by
    change (65536 * b) >>> 2 + 12 = (jMin + 65536 * b - (jMin - 48)) / 4; rw [Nat.shiftRight_eq_div_pow]; omega
  have hU0_ge48 : (jMin - 48) + 48 ≤ U0 := by change (jMin - 48) + 48 ≤ jMin + 65536 * b; omega
  rw [hidx1, hc2, hc4]
  refine ⟨prev5Fine_sound 32 (jMin - 48) U0 b1.w2 (by omega) (by omega) (by omega),
    prev5Fine_sound 36 (jMin - 48) U0 b1.w3 (by omega) (by omega) (by omega),
    prev5S2_sound (jMin - 48) U0 b2.w4 (by omega) (by omega) hU0_5 (by omega) (by omega),
    prev5S2_sound (jMin - 48) U0 b2.w5 (by omega) (by omega) hU0_5 (by omega) (by omega),
    prev5S4_sound 36 (jMin - 48) U0 b4.w6 (by omega) hU0_div4 hb4 hU0_5 (by omega) (by omega),
    prev5S4_sound 32 (jMin - 48) U0 b4.w7 (by omega) hU0_div4 hb4 hU0_5 (by omega) (by omega), ?_⟩
  by_cases hge8 : 136052740 ≤ U0
  · have hble : Nat.ble 136052740 U0 = true := by simpa [Nat.ble_eq] using hge8
    simp only [hble, ↓reduceIte]
    change (prev5S4 32 ((U0 - 136052736) >>> 2) U0 b4.w8).1 = _ ∧ (prev5S4 32 ((U0 - 136052736) >>> 2) U0 b4.w8).2 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact prev5S4_sound 32 136052736 U0 b4.w8 (by omega) hU0_div4 (by decide) hU0_5 (by omega) (by omega)
  · have hble : Nat.ble 136052740 U0 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; exact hge8 h
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    have hU0_le : U0 ≤ 136052736 := by omega
    exact ⟨(word_zero _ _ fun i _ => readFineAt_of_lt 4 32 136052736 _ _ (by omega)).symm,
      (word_zero _ _ fun i _ => by rw [readFineAt_of_lt 4 32 136052736 _ _ (by omega)]; simp).symm⟩

end TeleStepA1
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem sliceFine12_lt (startBin nBins : ℕ) :
    sliceFine12 startBin nBins < 2 ^ (12 * nBins) := by
  rw [← sliceFine12Param_eq]
  exact sliceFine12Param_lt _ _ _ startBin nBins

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem expandLor_step (S w d logG : ℕ) (hw : 0 < w) (h2w : 2 * w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + (d + 1)), f i < 2 ^ w) :
    let h := 2 ^ d
    let k := w * h
    let sh := (S - w) * h
    let m := HatBase.rep (S * h) (2 ^ (logG + 1)) (2 ^ k - 1)
    let x := HatBase.word (2 ^ (S * 2 ^ (d + 1))) (2 ^ logG) (bPack w (d + 1) f)
    Nat.land (Nat.lor x (Nat.shiftLeft x sh)) m =
      HatBase.word (2 ^ (S * h)) (2 ^ (logG + 1)) (bPack w d f) := by
  intro h k sh m x
  have hh : 0 < h := Nat.two_pow_pos d
  have hwS : w ≤ S := Nat.le_trans (Nat.le_mul_of_pos_left w (by norm_num)) h2w
  have hSh_pos : 0 < S * h := Nat.mul_pos (Nat.lt_of_lt_of_le hw hwS) hh
  have hk_le_sh : k ≤ sh := by
    have : w ≤ S - w := Nat.le_sub_of_add_le (by rw [← two_mul]; exact h2w)
    exact Nat.mul_le_mul_right h this
  have h2k_le_Sh : 2 * k ≤ S * h := by
    calc 2 * k = (2 * w) * h := by ring
      _ ≤ S * h := Nat.mul_le_mul_right h h2w
  have hk_le_Sh : k ≤ S * h := Nat.mul_le_mul_right h hwS
  have hsh_add_2k : sh + 2 * k ≤ 2 * S * h := by
    have h1 : (S - w) + 2 * w = S + w := by
      rw [two_mul, ← Nat.add_assoc, Nat.sub_add_cancel hwS]
    have h2 : S + w ≤ 2 * S := by rw [two_mul]; exact Nat.add_le_add_left hwS S
    calc sh + 2 * k = ((S - w) + 2 * w) * h := by ring
      _ = (S + w) * h := by rw [h1]
      _ ≤ (2 * S) * h := Nat.mul_le_mul_right h h2
      _ = 2 * S * h := by ring
  have hbp : ∀ q < 2 ^ (logG + 1), bPack w d f q < 2 ^ k := by
    refine bPack_lt w d (logG + 1) f (fun i hi => hf i ?_)
    rwa [show logG + (d + 1) = logG + 1 + d by ring]
  have hbp_Sh : ∀ q < 2 ^ (logG + 1), bPack w d f q < 2 ^ (S * h) := fun q hq =>
    (hbp q hq).trans_le (Nat.pow_le_pow_right (by norm_num) hk_le_Sh)
  have hpair_lt : ∀ g < 2 ^ logG, bPack w (d + 1) f g < 2 ^ (2 * k) := by
    intro g hg
    rw [bPack_succ]
    have hA := hbp (2 * g) (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hg two_pos)
    have hB := hbp (2 * g + 1) (by rw [pow_succ']; exact two_mul_add_one_lt hg)
    have hB1 : bPack w d f (2 * g + 1) + 1 ≤ 2 ^ k := hB
    calc bPack w d f (2 * g) + 2 ^ k * bPack w d f (2 * g + 1)
        < 2 ^ k + 2 ^ k * bPack w d f (2 * g + 1) := Nat.add_lt_add_right hA _
      _ = 2 ^ k * (bPack w d f (2 * g + 1) + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hB1
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hpair_2S : ∀ g < 2 ^ logG, bPack w (d + 1) f g < 2 ^ (2 * S * h) := fun g hg =>
    (hpair_lt g hg).trans_le (Nat.pow_le_pow_right (by norm_num)
      (h2k_le_Sh.trans (Nat.le_mul_of_pos_left (S * h) two_pos |> fun z => by rwa [← mul_assoc] at z)))
  have hsh_lt : ∀ g < 2 ^ logG, 2 ^ sh * bPack w (d + 1) f g < 2 ^ (2 * S * h) := by
    intro g hg
    have h1 := Nat.mul_lt_mul_of_pos_left (hpair_lt g hg) (Nat.two_pow_pos sh)
    rw [← pow_add] at h1
    exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) hsh_add_2k)
  have hx_eq : x = HatBase.word (2 ^ (2 * S * h)) (2 ^ logG) (bPack w (d + 1) f) := by
    dsimp only [x]
    rw [show S * 2 ^ (d + 1) = 2 * S * h by dsimp only [h]; rw [pow_succ']; ring]
  have hxsh_eq : x <<< sh = HatBase.word (2 ^ (2 * S * h)) (2 ^ logG)
      (fun g => 2 ^ sh * bPack w (d + 1) f g) := by
    rw [hx_eq, Nat.shiftLeft_eq, HatBase.word_mul_right]
    exact HatBase.word_congr _ _ (fun g _ => mul_comm _ _)
  have hm_lt1 : 2 ^ k - 1 < 2 ^ (S * h) := by
    have h2 : 2 ^ k ≤ 2 ^ (S * h) := Nat.pow_le_pow_right (by norm_num) hk_le_Sh
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one) h2
  apply Nat.eq_of_testBit_eq
  intro p
  change ((x ||| (x <<< sh)) &&& m).testBit p = _
  rw [Nat.testBit_and, Nat.testBit_or]
  by_cases hp : p < S * h * 2 ^ (logG + 1)
  · let q := p / (S * h)
    let r := p % (S * h)
    have hq : q < 2 ^ (logG + 1) := Nat.div_lt_of_lt_mul (mul_comm (S * h) (2 ^ (logG + 1)) ▸ hp)
    have hr : r < S * h := Nat.mod_lt p hSh_pos
    have hp_eq : p = S * h * q + r := (Nat.div_add_mod p (S * h)).symm
    rw [hp_eq, HatBase.rep_bit (S * h) (2 ^ (logG + 1)) _ q r hSh_pos hm_lt1 hq hr,
      HatBase.bit_word hbp_Sh hq hr, Nat.testBit_two_pow_sub_one]
    by_cases hrk : r < k
    · simp only [hrk, decide_true, Bool.and_true]
      let g := q / 2
      have hg : g < 2 ^ logG := by
        have : q < 2 * 2 ^ logG := by rwa [pow_succ'] at hq
        exact Nat.div_lt_of_lt_mul this
      have hr2S : r < 2 * S * h := hr.trans_le (by
        have : S * h ≤ 2 * (S * h) := Nat.le_mul_of_pos_left _ two_pos
        rwa [← mul_assoc] at this)
      have hqpar : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
      rcases hqpar with hq0 | hq1
      · have hq_eq : q = 2 * g := by
          have := Nat.div_add_mod q 2
          rw [hq0, add_zero] at this
          exact this.symm
        have hp2 : S * h * q + r = 2 * S * h * g + r := by rw [hq_eq]; ring
        have hA_lt := hbp (2 * g) (by rwa [← hq_eq])
        have hbit1 : (bPack w d f (2 * g) + 2 ^ k * bPack w d f (2 * g + 1)).testBit r =
            (bPack w d f (2 * g)).testBit r := testBit_add_pow2_lt hA_lt hrk
        have hbit2 : (2 ^ sh * bPack w (d + 1) f g).testBit r = false := by
          have h0 := testBit_add_pow2_lt (a := 0) (b := bPack w (d + 1) f g) (k := sh) (j := r)
            (Nat.two_pow_pos sh) (hrk.trans_le hk_le_sh)
          rw [zero_add, Nat.zero_testBit] at h0
          exact h0
        rw [hp2, hxsh_eq, hx_eq, HatBase.bit_word hpair_2S hg hr2S,
          HatBase.bit_word hsh_lt hg hr2S, hq_eq, hbit2, bPack_succ, hbit1, Bool.or_false]
      · have hq_eq : q = 2 * g + 1 := by
          have := Nat.div_add_mod q 2
          rw [hq1] at this
          exact this.symm
        have hp2 : S * h * q + r = 2 * S * h * g + (S * h + r) := by rw [hq_eq]; ring
        have hShr_lt : S * h + r < 2 * S * h := by
          calc S * h + r < S * h + S * h := Nat.add_lt_add_left hr _
            _ = 2 * S * h := by ring
        have hA_lt := hbp (2 * g) (by
          have : 2 * g < q := by rw [hq_eq]; exact Nat.lt_succ_self _
          exact this.trans hq)
        have hsh_le : sh ≤ S * h + r := by
          have h1 : sh ≤ S * h := Nat.mul_le_mul_right h (Nat.sub_le S w)
          exact h1.trans (Nat.le_add_right _ _)
        have hsub_sh : S * h + r - sh = k + r := by
          have h1 : S * h = sh + k := by
            dsimp only [sh, k]
            rw [← Nat.add_mul, Nat.sub_add_cancel hwS]
          rw [h1, Nat.add_assoc, Nat.add_sub_cancel_left]
        rw [hp2, hxsh_eq, hx_eq, HatBase.bit_word hpair_2S hg hShr_lt,
          HatBase.bit_word hsh_lt hg hShr_lt, hq_eq]
        have hbit1 : (bPack w (d + 1) f g).testBit (S * h + r) = false :=
          Nat.testBit_lt_two_pow ((hpair_lt g hg).trans_le
            (Nat.pow_le_pow_right (by norm_num) (h2k_le_Sh.trans (Nat.le_add_right _ _))))
        have hbit2 : (2 ^ sh * bPack w (d + 1) f g).testBit (S * h + r) =
            (bPack w d f (2 * g + 1)).testBit r := by
          have h0 := testBit_add_pow2_ge (a := 0) (b := bPack w (d + 1) f g) (k := sh)
            (j := S * h + r) (Nat.two_pow_pos sh) hsh_le
          rw [zero_add, hsub_sh] at h0
          rw [h0, bPack_succ, testBit_add_pow2_ge hA_lt (Nat.le_add_right k r),
            Nat.add_sub_cancel_left]
        rw [hbit1, hbit2, Bool.false_or]
    · simp only [hrk, decide_false, Bool.and_false]
      have hge : k ≤ r := Nat.le_of_not_lt hrk
      exact (Nat.testBit_lt_two_pow ((hbp q hq).trans_le
        (Nat.pow_le_pow_right (by norm_num) hge))).symm
  · have hbig : 2 ^ (S * h * 2 ^ (logG + 1)) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hp)
    have hm_lt : m < 2 ^ (S * h * 2 ^ (logG + 1)) := by
      dsimp only [m]
      rw [HatBase.rep_eq (S * h) (2 ^ (logG + 1)) _ hSh_pos]
      exact HatBase.word_lt (S * h) (2 ^ (logG + 1)) _ (fun _ _ => hm_lt1)
    rw [Nat.testBit_lt_two_pow (hm_lt.trans_le hbig), Bool.and_false,
      Nat.testBit_lt_two_pow ((HatBase.word_lt (S * h) (2 ^ (logG + 1)) _ hbp_Sh).trans_le hbig)]

theorem expandLor_aux (S w : ℕ) (hw : 0 < w) (h2w : 2 * w ≤ S) (f : ℕ → ℕ) :
    ∀ (d logG : ℕ), (∀ i < 2 ^ (logG + d), f i < 2 ^ w) →
      expandLor (mkLorMasks S w d logG)
        (HatBase.word (2 ^ (S * 2 ^ d)) (2 ^ logG) (bPack w d f)) =
      HatBase.word (2 ^ S) (2 ^ (logG + d)) f
  | 0, logG, _ => by
    simp only [mkLorMasks, expandLor, pow_zero, mul_one, add_zero]
    exact HatBase.word_congr _ _ (fun g _ => by
      simp only [bPack, HatBase.word, pow_zero, Finset.range_one, Finset.sum_singleton,
        mul_one, add_zero])
  | d + 1, logG, hf => by
    unfold mkLorMasks expandLor
    have h1d : Nat.shiftLeft 1 d = 2 ^ d := Nat.one_shiftLeft d
    have hwS : w ≤ S := Nat.le_trans (Nat.le_mul_of_pos_left w (by norm_num)) h2w
    have hSh_pos : 0 < S * 2 ^ d :=
      Nat.mul_pos (Nat.lt_of_lt_of_le hw hwS) (Nat.two_pow_pos d)
    have hmlt : 2 ^ (w * 2 ^ d) - 1 < 2 ^ (S * 2 ^ d) :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hwS))
    have hmask : HatBase.rep2T (Nat.mul S (Nat.shiftLeft 1 d)) (Nat.add logG 1)
        (onesMask (Nat.mul w (Nat.shiftLeft 1 d))) =
        HatBase.rep (S * 2 ^ d) (2 ^ (logG + 1)) (2 ^ (w * 2 ^ d) - 1) := by
      rw [h1d]
      change HatBase.rep2T (S * 2 ^ d) (logG + 1) (onesMask (w * 2 ^ d)) = _
      rw [onesMask_eq]
      exact HatBase.rep2T_eq_rep (logG + 1) (S * 2 ^ d) _ hSh_pos hmlt
    have hsh : Nat.mul (Nat.sub S w) (Nat.shiftLeft 1 d) = (S - w) * 2 ^ d := by
      rw [h1d]; rfl
    rw [hmask, hsh]
    have hstep := expandLor_step S w d logG hw h2w f hf
    rw [hstep]
    have hidx : logG + 1 + d = logG + (d + 1) := by ring
    have ih := expandLor_aux S w hw h2w f d (logG + 1) (fun i hi => hf i (hidx ▸ hi))
    rwa [hidx] at ih

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA3
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem hat4Direct48_expand60_eq (prev1 prev2 raw12 : ℕ)
    (hprev1 : prev1 < 2 ^ 12) (hprev2 : prev2 < 2 ^ 24) (hraw : raw12 < 2 ^ (12 * 2 ^ 20)) :
    expand48to60 18 (masks48to60 18)
      (hat4Direct48 (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
        prev1 prev2 raw12) =
    hat4Word 60 18 (mkHatEvenMask2T 60 19) (mkHatMasks 60 19)
      (mkHatEvenMask2T 60 18) (mkHatMasks 60 18) prev1 prev2
      (expand12to60 20 (masks12to60 20) raw12) := by
  let g : ℕ → ℕ := fun i => HatBase.lane 12 i raw12
  have hg : ∀ i < 2 ^ 20, g i < 2 ^ 12 := fun i _ => Nat.mod_lt _ (Nat.two_pow_pos 12)
  have h2_19 : 2 * 2 ^ 19 = 2 ^ 20 := (pow_succ' 2 19).symm
  have h2_18 : 2 * 2 ^ 18 = 2 ^ 19 := (pow_succ' 2 18).symm
  have hg2 : ∀ i < 2 * 2 ^ 19, g i < 2 ^ 12 := fun i hi => hg i (h2_19 ▸ hi)
  have hraw_w : raw12 = HatBase.word (2 ^ 12) (2 ^ 20) g :=
    (word_lane_of_lt 12 (2 ^ 20) raw12 hraw).symm
  have hraw_w2 : raw12 = HatBase.word (2 ^ 12) (2 * 2 ^ 19) g := h2_19.symm ▸ hraw_w
  let out1 : ℕ → ℕ := fun c =>
    (if c = 0 then prev1 else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)
  have hout1_24 : ∀ c < 2 ^ 19, out1 c < 2 ^ 24 := by
    intro c hc
    have hA : (if c = 0 then prev1 else g (2 * c - 1)) < 2 ^ 12 := by
      cases c with
      | zero => exact hprev1
      | succ c' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hg2 _ (two_mul_succ_sub_one_lt hc)
    have hB : g (2 * c) < 2 ^ 12 := hg2 (2 * c) (Nat.mul_lt_mul_of_pos_left hc two_pos)
    have hC : g (2 * c + 1) < 2 ^ 12 := hg2 (2 * c + 1) (two_mul_add_one_lt_a3 hc)
    have h4 : 4 * 2 ^ 12 ≤ 2 ^ 24 := by norm_num
    dsimp only [out1]
    calc (if c = 0 then prev1 else g (2 * c - 1)) + 2 * g (2 * c) + g (2 * c + 1)
        < 2 ^ 12 + 2 * 2 ^ 12 + 2 ^ 12 :=
          Nat.add_lt_add (Nat.add_lt_add hA (Nat.mul_lt_mul_of_pos_left hB two_pos)) hC
      _ = 4 * 2 ^ 12 := by ring
      _ ≤ 2 ^ 24 := h4
  have hout1_24b : ∀ j < 2 * 2 ^ 18, out1 j < 2 ^ 24 := fun j hj => hout1_24 j (h2_18 ▸ hj)
  let out2 : ℕ → ℕ := fun c =>
    (if c = 0 then prev2 else out1 (2 * c - 1)) + 2 * out1 (2 * c) + out1 (2 * c + 1)
  have hout2_48 : ∀ c < 2 ^ 18, out2 c < 2 ^ 48 := by
    intro c hc
    have hA : (if c = 0 then prev2 else out1 (2 * c - 1)) < 2 ^ 24 := by
      cases c with
      | zero => exact hprev2
      | succ c' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hout1_24b _ (two_mul_succ_sub_one_lt hc)
    have hB : out1 (2 * c) < 2 ^ 24 := hout1_24b (2 * c) (Nat.mul_lt_mul_of_pos_left hc two_pos)
    have hC : out1 (2 * c + 1) < 2 ^ 24 := hout1_24b (2 * c + 1) (two_mul_add_one_lt_a3 hc)
    have h4 : 4 * 2 ^ 24 ≤ 2 ^ 48 := by norm_num
    dsimp only [out2]
    calc (if c = 0 then prev2 else out1 (2 * c - 1)) + 2 * out1 (2 * c) + out1 (2 * c + 1)
        < 2 ^ 24 + 2 * 2 ^ 24 + 2 ^ 24 :=
          Nat.add_lt_add (Nat.add_lt_add hA (Nat.mul_lt_mul_of_pos_left hB two_pos)) hC
      _ = 4 * 2 ^ 24 := by ring
      _ ≤ 2 ^ 48 := h4
  have hm12 : HatBase.rep2T 24 19 (onesMask 12) = HatBase.rep (2 * 12) (2 ^ 19) (2 ^ 12 - 1) := by
    rw [onesMask_eq]
    exact HatBase.rep2T_eq_rep 19 24 (2 ^ 12 - 1) (by norm_num) (by norm_num)
  have hm24 : HatBase.rep2T 48 18 (onesMask 24) = HatBase.rep (2 * 24) (2 ^ 18) (2 ^ 24 - 1) := by
    rw [onesMask_eq]
    exact HatBase.rep2T_eq_rep 18 48 (2 ^ 24 - 1) (by norm_num) (by norm_num)
  have hy24 : hat2Direct24 (HatBase.rep2T 24 19 (onesMask 12)) prev1 raw12 =
      HatBase.word (2 ^ 24) (2 * 2 ^ 18) out1 := by
    change hat2Wide 12 (HatBase.rep2T 24 19 (onesMask 12)) prev1 raw12 = _
    rw [hm12, h2_18]
    exact hat2Wide_word 12 (2 ^ 19) (by norm_num) g prev1 raw12 hprev1 hg2 hraw_w2
  have hz48 : hat4Direct48 (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
      prev1 prev2 raw12 = HatBase.word (2 ^ 48) (2 ^ 18) out2 := by
    change hat2Wide 24 (HatBase.rep2T 48 18 (onesMask 24)) prev2
      (hat2Direct24 (HatBase.rep2T 24 19 (onesMask 12)) prev1 raw12) = _
    rw [hm24]
    exact hat2Wide_word 24 (2 ^ 18) (by norm_num) out1 prev2 _ hprev2 hout1_24b hy24
  have hlhs : expand48to60 18 (masks48to60 18)
      (hat4Direct48 (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
        prev1 prev2 raw12) = HatBase.word (2 ^ 60) (2 ^ 18) out2 := by
    rw [hz48]
    exact expand48to60_sound 18 out2 hout2_48
  have hraw60 : expand12to60 20 (masks12to60 20) raw12 = HatBase.word (2 ^ 60) (2 * 2 ^ 19) g := by
    rw [hraw_w, expand12to60_sound 20 g hg, h2_19]
  have hev1 : mkHatEvenMask2T 60 19 = HatBase.rep (2 * 60) (2 ^ 19) ((1 <<< 60) - 1) := by
    rw [mkHatEvenMask2T_eq 60 19 (by norm_num)]; rfl
  have hev2 : mkHatEvenMask2T 60 18 = HatBase.rep (2 * 60) (2 ^ 18) ((1 <<< 60) - 1) := by
    rw [mkHatEvenMask2T_eq 60 18 (by norm_num)]; rfl
  have hms1 : mkHatMasks 60 19 = HatBase.mkMasks (2 * 60) 60 19 0 := rfl
  have hms2 : mkHatMasks 60 18 = HatBase.mkMasks (2 * 60) 60 18 0 := rfl
  have hy60 := (hat2Word_word_sound 60 19 (2 ^ 19) (by norm_num) (le_refl _) g prev1
    (expand12to60 20 (masks12to60 20) raw12)
    (hprev1.trans (by norm_num))
    (fun i hi => (hg2 i hi).trans (by norm_num))
    (fun c hc => (hout1_24 c hc).trans (by norm_num)) hraw60).1
  have hy60b : hat2Word 60 19 (HatBase.rep (2 * 60) (2 ^ 19) ((1 <<< 60) - 1))
      (HatBase.mkMasks (2 * 60) 60 19 0) prev1 (expand12to60 20 (masks12to60 20) raw12) =
      HatBase.word (2 ^ 60) (2 * 2 ^ 18) out1 := h2_18.symm ▸ hy60
  have hz60 := (hat2Word_word_sound 60 18 (2 ^ 18) (by norm_num) (le_refl _) out1 prev2
    (hat2Word 60 19 (HatBase.rep (2 * 60) (2 ^ 19) ((1 <<< 60) - 1))
      (HatBase.mkMasks (2 * 60) 60 19 0) prev1 (expand12to60 20 (masks12to60 20) raw12))
    (hprev2.trans (by norm_num))
    (fun j hj => (hout1_24b j hj).trans (by norm_num))
    (fun c hc => (hout2_48 c hc).trans (by norm_num)) hy60b).1
  rw [hlhs]
  unfold hat4Word
  rw [hev1, hms1, hev2, hms2]
  exact hz60.symm

end BandFastA3
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem hat4Chunked20Aux_eq_linAux (startFine : ℕ) :
    ∀ (rem idx shDst acc : ℕ),
      hat4Chunked20Aux (masks12to60 20) (mkHatEvenMask2T 60 19) (mkHatMasks 60 19)
        (mkHatEvenMask2T 60 18) (mkHatMasks 60 18)
        rem (Nat.add startFine (Nat.mul idx 1048576)) shDst acc =
      linAux 15728640
        (c4h1_sub60 (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
          (masks48to60 18) (onesMask (Nat.mul 12 1048576))
          T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
          startFine)
        rem idx shDst acc
  | 0, _, _, _ => rfl
  | rem + 1, idx, shDst, acc => by
    unfold hat4Chunked20Aux linAux
    dsimp only
    let finePos := Nat.add startFine (Nat.mul idx 1048576)
    let prev1 := if Nat.beq finePos 0 then 0 else sliceFine12 (Nat.sub finePos 1) 1
    let prev2 :=
      if Nat.beq finePos 0 then 0
      else
        let f_m3 := sliceFine12 (Nat.sub finePos 3) 1
        let f_m2 := sliceFine12 (Nat.sub finePos 2) 1
        Nat.add (Nat.add f_m3 (Nat.shiftLeft f_m2 1)) prev1
    have hprev1 : prev1 < 2 ^ 12 := by
      dsimp only [prev1]
      split_ifs
      · exact Nat.two_pow_pos 12
      · exact sliceFine12_lt _ 1
    have hprev2 : prev2 < 2 ^ 24 := by
      dsimp only [prev2]
      split_ifs
      · exact Nat.two_pow_pos 24
      · have h3 : sliceFine12 (Nat.sub finePos 3) 1 < 2 ^ 12 := sliceFine12_lt _ 1
        have h2 : sliceFine12 (Nat.sub finePos 2) 1 < 2 ^ 12 := sliceFine12_lt _ 1
        have hsh2 : Nat.shiftLeft (sliceFine12 (Nat.sub finePos 2) 1) 1 =
            2 * sliceFine12 (Nat.sub finePos 2) 1 := by
          change _ <<< 1 = _; rw [Nat.shiftLeft_eq, pow_one, mul_comm]
        have h4 : 4 * 2 ^ 12 ≤ 2 ^ 24 := by norm_num
        change sliceFine12 (Nat.sub finePos 3) 1 +
          Nat.shiftLeft (sliceFine12 (Nat.sub finePos 2) 1) 1 + prev1 < 2 ^ 24
        rw [hsh2]
        calc sliceFine12 (Nat.sub finePos 3) 1 + 2 * sliceFine12 (Nat.sub finePos 2) 1 + prev1
            < 2 ^ 12 + 2 * 2 ^ 12 + 2 ^ 12 :=
              Nat.add_lt_add (Nat.add_lt_add h3 (Nat.mul_lt_mul_of_pos_left h2 two_pos)) hprev1
          _ = 4 * 2 ^ 12 := by ring
          _ ≤ 2 ^ 24 := h4
    have hraw : sliceFine12 finePos 1048576 < 2 ^ (12 * 2 ^ 20) := by
      rw [← exp_12_1048576_eq]
      exact sliceFine12_lt finePos 1048576
    have hblk : hat4Word 60 18 (mkHatEvenMask2T 60 19) (mkHatMasks 60 19)
        (mkHatEvenMask2T 60 18) (mkHatMasks 60 18) prev1 prev2
        (expand12to60 20 (masks12to60 20) (sliceFine12 finePos 1048576)) =
        c4h1_sub60 (HatBase.rep2T 24 19 (onesMask 12)) (HatBase.rep2T 48 18 (onesMask 24))
          (masks48to60 18) (onesMask (Nat.mul 12 1048576))
          T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
          startFine idx := by
      unfold c4h1_sub60
      simp only [sliceFine12Param_eq]
      exact (hat4Direct48_expand60_eq prev1 prev2 _ hprev1 hprev2 hraw).symm
    have hpos : Nat.add (Nat.add startFine (Nat.mul idx 1048576)) 1048576 =
        Nat.add startFine (Nat.mul (Nat.add idx 1) 1048576) := by
      change startFine + idx * 1048576 + 1048576 = startFine + (idx + 1) * 1048576
      ring
    rw [hblk, hpos]
    exact hat4Chunked20Aux_eq_linAux startFine rem (Nat.add idx 1) (Nat.add shDst 15728640) _

end BandFastA4
end T784G4.Stage2

end
