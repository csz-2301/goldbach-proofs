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
theorem atoms_pow_apply (k n : ℕ) :
    (T784.LogSplit.atoms B ^ k) n =
      ∑ vec : Fin k → Atom B, if (∏ i : Fin k, atomVal (vec i)) = n then (1 : ℝ) else 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    simp only [ArithmeticFunction.one_apply, Fin.prod_univ_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_smul]
    by_cases h : n = 1
    · subst h; simp
    · have hne : (1 : ℕ) ≠ n := fun e => h e.symm
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    simp_rw [ih, atoms_eq_sum_atom]
    have hswap :
        ∑ x ∈ n.divisorsAntidiagonal,
          (∑ vec : Fin k → Atom B, if (∏ i : Fin k, atomVal (vec i)) = x.1 then (1 : ℝ) else 0) *
          (∑ a : Atom B, if atomVal a = x.2 then (1 : ℝ) else 0) =
        ∑ vec : Fin k → Atom B, ∑ a : Atom B,
          ∑ x ∈ n.divisorsAntidiagonal,
            (if (∏ i : Fin k, atomVal (vec i)) = x.1 then (1 : ℝ) else 0) *
            (if atomVal a = x.2 then (1 : ℝ) else 0) := by
      trans (∑ x ∈ n.divisorsAntidiagonal, ∑ vec : Fin k → Atom B, ∑ a : Atom B,
          (if (∏ i : Fin k, atomVal (vec i)) = x.1 then (1 : ℝ) else 0) *
          (if atomVal a = x.2 then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun vec _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vec _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ (vec : Fin k → Atom B) (a : Atom B),
        ∑ x ∈ n.divisorsAntidiagonal,
          (if (∏ i : Fin k, atomVal (vec i)) = x.1 then (1 : ℝ) else 0) *
          (if atomVal a = x.2 then (1 : ℝ) else 0) =
        if (∏ i : Fin k, atomVal (vec i)) * atomVal a = n then (1 : ℝ) else 0 := by
      intro vec a
      set p := ∏ i : Fin k, atomVal (vec i)
      set q := atomVal a
      have hp : 0 < p := Finset.prod_pos fun i _ => atomVal_pos (vec i)
      have hq : 0 < q := atomVal_pos a
      by_cases hmul : p * q = n
      · rw [ite_eq_left hmul]
        have hmem : (p, q) ∈ n.divisorsAntidiagonal := by
          rw [Nat.mem_divisorsAntidiagonal]
          exact ⟨hmul, Nat.ne_of_gt (by rw [← hmul]; exact Nat.mul_pos hp hq)⟩
        rw [Finset.sum_eq_single (p, q)]
        · simp
        · intro x _ hne
          by_cases hx1 : p = x.1
          · have hx2 : q ≠ x.2 := fun e => hne (Prod.ext hx1.symm e.symm)
            simp [hx2]
          · simp [hx1]
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hmul]
        apply Finset.sum_eq_zero
        intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        by_cases hx1 : p = x.1
        · have hx2 : q ≠ x.2 := by
            intro e
            apply hmul
            rw [hx1, e, hx.1]
          simp [hx2]
        · simp [hx1]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type']
    let e : (Fin k → Atom B) × Atom B ≃ (Fin (k + 1) → Atom B) :=
      (Equiv.prodComm (Fin k → Atom B) (Atom B)).trans (Fin.consEquiv (fun _ => Atom B))
    refine Fintype.sum_equiv e _ _ fun p => ?_
    have hprod : ∏ i : Fin (k + 1), atomVal (e p i) = (∏ i : Fin k, atomVal (p.1 i)) * atomVal p.2 := by
      dsimp [e]
      rw [Fin.prod_univ_succ]
      simp [mul_comm]
    rw [hprod]

theorem atoms_pow_ramp_sum (k : ℕ) (hk : 1 ≤ k) (U : ℕ) :
    ∑ n ∈ range (node U + 1),
      Real.log (n : ℝ) * (T784.LogSplit.atoms B ^ k) n *
        ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) =
    (1 / (M : ℝ)) * ∑ vec : Fin k → Atom B,
      (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
        ramp (U : ℝ) (L : ℝ) (∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  simp_rw [atoms_pow_apply]
  have hswap :
      ∑ n ∈ range (node U + 1),
        Real.log (n : ℝ) * (∑ vec : Fin k → Atom B, if (∏ i, atomVal (vec i)) = n then (1 : ℝ) else 0) *
          ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) =
      ∑ vec : Fin k → Atom B, ∑ n ∈ range (node U + 1),
        if (∏ i, atomVal (vec i)) = n then
          Real.log (n : ℝ) * ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ))
        else 0 := by
    trans (∑ n ∈ range (node U + 1), ∑ vec : Fin k → Atom B,
        if (∏ i, atomVal (vec i)) = n then
          Real.log (n : ℝ) * ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ))
        else 0)
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun vec _ => ?_
      split_ifs <;> ring
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vec _ => ?_
  set P := ∏ i : Fin k, atomVal (vec i)
  have hPpos : 0 < P := Finset.prod_pos fun i _ => atomVal_pos (vec i)
  have hlogP : Real.log (P : ℝ) = ∑ i : Fin k, Real.log (atomVal (vec i) : ℝ) := by
    dsimp [P]
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact (Nat.cast_pos.mpr (atomVal_pos (vec i))).ne'
  have hMlogP : (M : ℝ) * Real.log (P : ℝ) = ∑ i : Fin k, (M : ℝ) * Real.log (atomVal (vec i) : ℝ) := by
    rw [hlogP, Finset.mul_sum]
  by_cases hle : P ≤ node U
  · rw [Finset.sum_eq_single P]
    · simp only [ite_true, ← hMlogP]
      field_simp [hMne]
    · intro n _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · have hsum0 : ∑ n ∈ range (node U + 1),
        (if P = n then Real.log (n : ℝ) * ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hlt : n < P := by
        have := Finset.mem_range.mp hn
        omega
      simp [Nat.ne_of_gt hlt]
    rw [hsum0]
    have hgt : Real.exp ((U : ℝ) / (M : ℝ)) < (P : ℝ) := by
      have hfloor : node U < P := by omega
      have hlt_nat : (node U : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hfloor
      have hfl := Nat.lt_floor_add_one (Real.exp ((U : ℝ) / (M : ℝ)))
      dsimp [node] at hlt_nat
      linarith
    have hloggt : (U : ℝ) < (M : ℝ) * Real.log (P : ℝ) := by
      have h1 : (U : ℝ) / (M : ℝ) < Real.log (P : ℝ) := by
        rw [← Real.log_exp ((U : ℝ) / (M : ℝ))]
        exact Real.log_lt_log (Real.exp_pos _) hgt
      linarith [(div_lt_iff₀ hMpos).mp h1]
    have hramp0 : ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (P : ℝ)) = 0 := by
      unfold ramp
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rw [← hMlogP, hramp0, mul_zero, mul_zero]

theorem k1_main_eq (sm : SplitMap) :
    mainK1 sm = ∑ a : Atom B, (((off : ℝ) + (sm.bin (atomVal a) : ℝ) + sm.theta (atomVal a)) - deltaK 1) := by
  unfold mainK1
  exact k1_split2pt_sum_aux lenB (off : ℝ) (deltaK 1) sm
    (fun j hj => by have h := sm_h1_split2pt sm j; rw [ite_eq_left hj] at h; exact h)
    (fun a => sm.bin_lt (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a))

theorem k1_exact_lower (sm : SplitMap) (U : ℕ) (hU : jMin ≤ U) :
    mainK1 sm ≤
      ∑ vec : Fin 1 → Atom B,
        (∑ i : Fin 1, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
          ramp (U : ℝ) (L : ℝ) (∑ i : Fin 1, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) := by
  have hbelow : off + lenB < jMin - L := by decide
  have hLpos : (0 : ℝ) < (L : ℝ) := by norm_num [L]
  have hramp1 : ∀ a : Atom B,
      ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (atomVal a : ℝ)) = 1 := by
    intro a
    have hbl := sm.bin_log (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a)
    have hbt := sm.theta_bounds (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a)
    have hlt := sm.bin_lt (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a)
    have hle : (M : ℝ) * Real.log (atomVal a : ℝ) ≤ (U : ℝ) - (L : ℝ) := by
      have h1 : (M : ℝ) * Real.log (atomVal a : ℝ) ≤ ((off + sm.bin (atomVal a) : ℕ) : ℝ) + sm.theta (atomVal a) + eps1 := by
        linarith [(abs_le.mp hbl).1]
      have h2 : ((off + sm.bin (atomVal a) + 1 : ℕ) : ℝ) ≤ ((off + lenB : ℕ) : ℝ) := by exact_mod_cast (show off + sm.bin (atomVal a) + 1 ≤ off + lenB by omega)
      have h3 : ((off + lenB : ℕ) : ℝ) + 1 ≤ ((U - L : ℕ) : ℝ) := by exact_mod_cast (show off + lenB + 1 ≤ U - L by omega)
      have hUge : L ≤ U := by
        have : L ≤ jMin := by decide
        omega
      have hUL : ((U - L : ℕ) : ℝ) = (U : ℝ) - (L : ℝ) := Nat.cast_sub hUge
      have heps : eps1 ≤ 1 := by norm_num [eps1]
      push_cast at h1 h2 h3
      linarith
    unfold ramp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have hdiff : (U : ℝ) - (M : ℝ) * Real.log (atomVal a : ℝ) - ((U : ℝ) - (L : ℝ) - (M : ℝ) * Real.log (atomVal a : ℝ)) = (L : ℝ) := by ring
    rw [hdiff, div_self hLpos.ne']
  have h1 : ∑ vec : Fin 1 → Atom B,
      (∑ i : Fin 1, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
        ramp (U : ℝ) (L : ℝ) (∑ i : Fin 1, (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) =
      ∑ a : Atom B, (M : ℝ) * Real.log (atomVal a : ℝ) := by
    let e : (Fin 1 → Atom B) ≃ Atom B := Equiv.funUnique (Fin 1) (Atom B)
    refine Fintype.sum_equiv e _ _ fun vec => ?_
    simp only [Fin.sum_univ_one, hramp1, mul_one, e, Equiv.funUnique_apply]
    rfl
  rw [h1]
  have hlow : ∑ a : Atom B, (((off : ℝ) + (sm.bin (atomVal a) : ℝ) + sm.theta (atomVal a)) - deltaK 1) ≤
      ∑ a : Atom B, (M : ℝ) * Real.log (atomVal a : ℝ) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hbl := sm.bin_log (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a)
    push_cast at hbl
    have hd1 : deltaK 1 = eps1 := by unfold deltaK; ring
    rw [hd1]
    linarith [(abs_le.mp hbl).2]
  have hmain_eq := k1_main_eq sm
  linarith

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section SwarFusion
open Finset
open T784G4.Stage2.FusionBridge
theorem idxMul96_sound (f : ℕ → ℕ) (hf : ∀ u < 65536, f u < 2 ^ 80) :
    idxMul96 mkIdxMasks96 (word (2 ^ 96) 65536 f) =
      word (2 ^ 96) 65536 (fun u => u * f u) := by
  have hf96 : ∀ u < 65536, f u < 2 ^ 96 := fun u hu =>
    (hf u hu).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have haux : ∀ (rem : ℕ) (hrem : rem ≤ 16) (g : ℕ → ℕ),
      idxMul96Aux (16 - rem) (mkIdxMasks96Aux rem) (word (2 ^ 96) 65536 f) (word (2 ^ 96) 65536 g) =
      word (2 ^ 96) 65536 (fun u => g u + (∑ b ∈ Finset.Ico (16 - rem) 16, if (u >>> b) % 2 = 1 then 2 ^ b * f u else 0)) := by
    intro rem
    induction rem with
    | zero =>
      intro _ g
      simp [mkIdxMasks96Aux, idxMul96Aux]
    | succ r ih =>
      intro hr g
      have hb : 16 - (r + 1) < 16 := by omega
      have hsub : Nat.sub 15 r = 16 - (r + 1) := by change 15 - r = 16 - (r + 1); omega
      have hadd1 : Nat.add (16 - (r + 1)) 1 = 16 - r := by change (16 - (r + 1)) + 1 = 16 - r; omega
      unfold mkIdxMasks96Aux idxMul96Aux
      dsimp only
      rw [hsub, land_bitMask96_word (16 - (r + 1)) hb f hf96]
      have hsh : Nat.shiftLeft (word (2 ^ 96) 65536 (fun u => if (u >>> (16 - (r + 1))) % 2 = 1 then f u else 0))
            (16 - (r + 1)) =
          word (2 ^ 96) 65536 (fun u => if (u >>> (16 - (r + 1))) % 2 = 1 then 2 ^ (16 - (r + 1)) * f u else 0) := by
        change (word (2 ^ 96) 65536 _) <<< (16 - (r + 1)) = _
        rw [Nat.shiftLeft_eq, mul_comm, word_mul_left]
        apply word_congr
        intro u _
        split_ifs <;> ring
      rw [hsh]
      change idxMul96Aux (Nat.add (16 - (r + 1)) 1) (mkIdxMasks96Aux r) (word (2 ^ 96) 65536 f)
          (word (2 ^ 96) 65536 g + word (2 ^ 96) 65536 _) = _
      rw [word_add, hadd1, ih (by omega)]
      apply word_congr
      intro u _
      have hico : Finset.Ico (16 - (r + 1)) 16 = insert (16 - (r + 1)) (Finset.Ico (16 - r) 16) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      ring
  unfold idxMul96 mkIdxMasks96
  have h0 : (0 : ℕ) = word (2 ^ 96) 65536 (fun _ => 0) := (word_zero (2 ^ 96) 65536 (fun _ _ => rfl)).symm
  have hres := haux 16 (le_refl 16) (fun _ => 0)
  simp only [Nat.sub_self, zero_add] at hres
  rw [← h0] at hres
  rw [hres]
  apply word_congr
  intro u hu
  have hbin : ∀ (k n : ℕ), n < 2 ^ k → ∑ b ∈ range k, (if (n >>> b) % 2 = 1 then 2 ^ b else 0) = n := by
    intro k
    induction k with
    | zero => intro n hn; simp at hn ⊢; omega
    | succ k ihk =>
      intro n hn
      rw [Finset.sum_range_succ']
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
      have hshift : ∀ b : ℕ, (n >>> (b + 1)) % 2 = ((n / 2) >>> b) % 2 := by
        intro b
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul]
      have hsum : ∑ b ∈ range k, (if (n >>> (b + 1)) % 2 = 1 then 2 ^ (b + 1) else 0) =
          2 * ∑ b ∈ range k, (if ((n / 2) >>> b) % 2 = 1 then 2 ^ b else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hshift b, pow_succ']
        split_ifs <;> ring
      rw [hsum, ihk (n / 2) hdiv]
      simp only [Nat.shiftRight_zero, pow_zero]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · rw [h0]; simp; omega
      · rw [h1]; simp; omega
  have hpull : ∑ b ∈ Finset.Ico 0 16, (if (u >>> b) % 2 = 1 then 2 ^ b * f u else 0) =
      (∑ b ∈ range 16, if (u >>> b) % 2 = 1 then 2 ^ b else 0) * f u := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hpull, hbin 16 u (by norm_num; exact hu)]

end SwarFusion
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkExecB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1 : S2Band1Out :=
  let h2 := computeBand1_k2
  let m3A := computeBand1_m3A h2
  let m3B := computeBand1_m3B h2
  let h3_4 := computeBand1_h3_4 m3A
  let h3_5 := computeBand1_h3_5 m3A m3B
  let h3_6 := computeBand1_h3_6 m3A m3B
  let pre2 := Nat.sub winOff2 (Nat.mul 7 L1h)
  let pre3 := Nat.sub winOff3 (Nat.mul 5 L1h)
  let w2c := packWin16 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0)
  let w3c := packWin16 36 36 0 false winLen1 (slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2)
  let b1 := Nat.shiftRight
    (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
      (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17
  let b2 := computeBand1_b2 h2 pre2 w2c.2
  let b3 := computeBand1_b3 h2 h3_4.2 h3_5.2 pre3 w3c.2
  { ok1 := h2.ok && m3A.ok && m3B.ok && h3_4.1 && h3_5.1 && h3_6.1 && w2c.1 && w3c.1
    base1 := (b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ)
    w2 := w2c.2, w3 := w3c.2 }

end ChunkExecB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem finalizeDeltaBlk_word_eq (b oddRaw evenRaw : ℕ)
    (hok : (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).1 = true) :
    (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).2 =
      T784G4.Const.word (2 ^ deltaBits) streamBlk (fun u =>
        if streamBlk * b + u < nGrid then
          lane deltaBits u (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).2
        else deltaBias) := by
  rw [← fb_word_eq]
  obtain ⟨hbias, hguard, hhi36, hhi2, hms⟩ := mkS2FusionCtx_masks
  unfold finalizeDeltaBlk at hok ⊢
  dsimp only at hok ⊢
  set odd96 := if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then oddRaw
    else Nat.land oddRaw (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))
  set even96 := if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then evenRaw
    else Nat.land evenRaw (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))
  have hself := swarCheckBiased60_self_sound mkS2FusionCtx.bias59 mkS2FusionCtx.guard95
    mkS2FusionCtx.maskHi36 mkS2FusionCtx.maskHi2 odd96 even96 hbias hguard hhi36 hhi2 hok
  rw [hms, hself.2]
  change word (2 ^ 60) 65536 (fun u => 2 ^ 59 + lane 96 u odd96 - lane 96 u even96) =
    word (2 ^ 60) 65536 (fun u =>
      if 65536 * b + u < nGrid then
        lane 60 u (word (2 ^ 60) 65536 (fun v => 2 ^ 59 + lane 96 v odd96 - lane 96 v even96))
      else 2 ^ 59)
  apply word_congr
  intro u hu
  by_cases hlt : 65536 * b + u < nGrid
  · rw [ite_eq_left hlt, lane_word 60 65536 _ (fun v hv => (hself.1 v hv).2) hu]
  · rw [ite_eq_right hlt]
    have hble : Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hle := Nat.le_of_ble_eq_true h
        change 65536 * b + 65536 ≤ nGrid at hle; omega
    have hkeep : ¬ (u < Nat.sub nGrid (Nat.mul 65536 b)) := by
      change ¬ (u < nGrid - 65536 * b); omega
    have ho0 : lane 96 u odd96 = 0 := by
      change lane 96 u (if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then oddRaw
        else Nat.land oddRaw (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))) = 0
      rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [land_mask96_lane, ite_eq_right hkeep]
    have he0 : lane 96 u even96 = 0 := by
      change lane 96 u (if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then evenRaw
        else Nat.land evenRaw (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))) = 0
      rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [land_mask96_lane, ite_eq_right hkeep]
    rw [ho0, he0]
    norm_num

theorem deltaBlk_word_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ)
    (hok : (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).1 = true) :
    (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).2 =
      T784G4.Const.word (2 ^ deltaBits) streamBlk (fun u =>
        if streamBlk * b + u < nGrid then
          lane deltaBits u (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b).2
        else deltaBias) := by
  unfold buildDeltaBlkReal at hok ⊢
  extract_lets at hok ⊢
  exact finalizeDeltaBlk_word_eq b _ _ hok

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_pqConvPair_eq (a0 a1 b0 b1 : ℕ) (f g : ℕ → ℕ) (L : ℕ)
    (ha0 : a0 = ∑ i ∈ range L, f i) (ha1 : a1 = ∑ i ∈ range L, i * f i)
    (hb0 : b0 = ∑ i ∈ range L, g i) (hb1 : b1 = ∑ i ∈ range L, i * g i) :
    (pqConvPair a0 a1 b0 b1).1 = ∑ j ∈ range (2 * L), conv f g L L j ∧
    (pqConvPair a0 a1 b0 b1).2 = ∑ j ∈ range (2 * L), j * conv f g L L j := by
  have hcp := conv_pq_sum_eq f g L
  unfold pqConvPair
  refine ⟨?_, ?_⟩
  · change a0 * b0 = _; rw [ha0, hb0, hcp.1]
  · change a1 * b0 + a0 * b1 = _; rw [ha0, ha1, hb0, hb1, hcp.2]; ring

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3B2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_elim (Q : S2Band1Out → Prop)
    (h : ∀ (h2 : S2B1H2) (m3A : S2B1M3A) (m3B : S2B1M3B)
      (h3_4 h3_5 h3_6 : Bool × ℕ) (pre2 pre3 : ℕ) (w2c w3c : Bool × ℕ) (b1 b2 b3 : ℕ),
      h2 = computeBand1_k2 →
      m3A = computeBand1_m3A h2 →
      m3B = computeBand1_m3B h2 →
      h3_4 = computeBand1_h3_4 m3A →
      h3_5 = computeBand1_h3_5 m3A m3B →
      h3_6 = computeBand1_h3_6 m3A m3B →
      pre2 = Nat.sub winOff2 (Nat.mul 7 L1h) →
      pre3 = Nat.sub winOff3 (Nat.mul 5 L1h) →
      w2c = packWin16 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0) →
      w3c = packWin16 36 36 0 false winLen1 (slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2) →
      b1 = Nat.shiftRight
        (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
          (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17 →
      b2 = computeBand1_b2 h2 pre2 w2c.2 →
      b3 = computeBand1_b3 h2 h3_4.2 h3_5.2 pre3 w3c.2 →
      Q { ok1 := h2.ok && m3A.ok && m3B.ok && h3_4.1 && h3_5.1 && h3_6.1 && w2c.1 && w3c.1
          base1 := (b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ)
          w2 := w2c.2, w3 := w3c.2 }) :
    Q computeBand1 := by
  let h2 := computeBand1_k2
  let m3A := computeBand1_m3A h2
  let m3B := computeBand1_m3B h2
  let h3_4 := computeBand1_h3_4 m3A
  let h3_5 := computeBand1_h3_5 m3A m3B
  let h3_6 := computeBand1_h3_6 m3A m3B
  let pre2 := Nat.sub winOff2 (Nat.mul 7 L1h)
  let pre3 := Nat.sub winOff3 (Nat.mul 5 L1h)
  let w2c := packWin16 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0)
  let w3c := packWin16 36 36 0 false winLen1 (slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2)
  let b1 := Nat.shiftRight
    (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
      (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17
  let b2 := computeBand1_b2 h2 pre2 w2c.2
  let b3 := computeBand1_b3 h2 h3_4.2 h3_5.2 pre3 w3c.2
  exact h h2 m3A m3B h3_4 h3_5 h3_6 pre2 pre3 w2c w3c b1 b2 b3
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band1K3B2
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem s2ExtSeq6_sum6_bound (p f : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (hsum : ∀ i < n, sum6Window p f i < 2 ^ 96) (k : ℕ) :
    (∑ d ∈ range 6, s2ExtSeq6 p f n (k + d)) < 2 ^ 96 := by
  by_cases hk : k < n
  · rw [← s2Sum6Window_eq_extSeq6 p f n k hk]; exact hsum k hk
  · have hn1 : n - 1 < n := by omega
    have hbound : ∑ d ∈ range 6, s2ExtSeq6 p f n (k + d) ≤
        ∑ d ∈ range 6, s2ExtSeq6 p f n ((n - 1) + d) := by
      have hico1 : ∑ d ∈ range 6, s2ExtSeq6 p f n (k + d) = ∑ j ∈ Finset.Ico k (k + 6), s2ExtSeq6 p f n j := by
        rw [Finset.sum_Ico_eq_sum_range]; simp
      have hico2 : ∑ d ∈ range 6, s2ExtSeq6 p f n ((n - 1) + d) = ∑ j ∈ Finset.Ico (n - 1) (n - 1 + 6), s2ExtSeq6 p f n j := by
        rw [Finset.sum_Ico_eq_sum_range]; simp
      rw [hico1, hico2]
      have hfilt : ∑ j ∈ Finset.Ico k (k + 6), s2ExtSeq6 p f n j =
          ∑ j ∈ (Finset.Ico k (k + 6)).filter (· < n + 5), s2ExtSeq6 p f n j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · dsimp only [s2ExtSeq6]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => by simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢; omega)
        (fun _ _ _ => Nat.zero_le _)
    exact hbound.trans_lt (by rw [← s2Sum6Window_eq_extSeq6 p f n (n - 1) hn1]; exact hsum (n - 1) hn1)

theorem s2SlidingSum6Word96_word (p f : ℕ → ℕ) (n prev5 w : ℕ) (hn : 0 < n)
    (hprev : prev5 = word (2 ^ 96) 5 p) (hw : w = word (2 ^ 96) n f)
    (hsum : ∀ i < n, sum6Window p f i < 2 ^ 96) :
    slidingSum6Word96 prev5 w =
      word (2 ^ 96) (5 + n) (fun k => ∑ d ∈ range 6, s2ExtSeq6 p f n (k + d)) ∧
    slidingSum6Word96 prev5 w &&& ((1 <<< (96 * n)) - 1) =
      word (2 ^ 96) n (sum6Window p f) := by
  have hext6_lt : ∀ k : ℕ, (∑ d ∈ range 6, s2ExtSeq6 p f n (k + d)) < 2 ^ 96 :=
    s2ExtSeq6_sum6_bound p f n hn hsum
  have hext_lt : ∀ k : ℕ, s2ExtSeq6 p f n k < 2 ^ 96 := fun k =>
    lt_of_le_of_lt (by simpa using Finset.single_le_sum (fun d _ => Nat.zero_le (s2ExtSeq6 p f n (k + d))) (mem_range.mpr (show 0 < 6 by decide))) (hext6_lt k)
  have hext2_lt : ∀ k : ℕ, s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1) < 2 ^ 96 := fun k => by
    have h0 : s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1) ≤ ∑ d ∈ range 6, s2ExtSeq6 p f n (k + d) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]; omega
    exact h0.trans_lt (hext6_lt k)
  have hp_lt : ∀ j < 5, p j < 2 ^ 96 := fun j hj => by simpa [s2ExtSeq6, hj] using hext_lt j
  have hprev_lt : prev5 < 2 ^ (96 * 5) := by rw [hprev]; exact word_lt 96 5 p hp_lt
  have hmask480 : prev5 &&& ((1 <<< 480) - 1) = prev5 := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hprev_lt]
  have hshl480 : w <<< 480 = (2 ^ 96) ^ 5 * w := by
    rw [Nat.shiftLeft_eq, show (480 : ℕ) = 96 * 5 by decide, Nat.pow_mul, mul_comm]
  have hfull_eq : (prev5 &&& ((1 <<< 480) - 1)) + (w <<< 480) =
      word (2 ^ 96) (5 + n + 5) (s2ExtSeq6 p f n) := by
    rw [hmask480, hshl480, hprev, hw]
    have hsp : word (2 ^ 96) (5 + n) (s2ExtSeq6 p f n) = word (2 ^ 96) 5 p + (2 ^ 96) ^ 5 * word (2 ^ 96) n f := by
      rw [word_split]
      have h1 : word (2 ^ 96) 5 (s2ExtSeq6 p f n) = word (2 ^ 96) 5 p := word_congr _ _ fun j hj => by simp [s2ExtSeq6, hj]
      have h2 : word (2 ^ 96) n (fun j => s2ExtSeq6 p f n (5 + j)) = word (2 ^ 96) n f :=
        word_congr _ _ fun j hj => by simp [s2ExtSeq6, show ¬ (5 + j < 5) by omega, show 5 + j < 5 + n by omega]
      rw [h1, h2]
    rw [← hsp, word_extend (2 ^ 96) (5 + n) 5 (s2ExtSeq6 p f n) (fun k hk1 _ => by
      simp [s2ExtSeq6, show ¬ (k < 5) by omega, show ¬ (k < 5 + n) by omega])]
  have hs2_eq : (prev5 &&& ((1 <<< 480) - 1)) + (w <<< 480) + (((prev5 &&& ((1 <<< 480) - 1)) + (w <<< 480)) >>> 96) =
      word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1)) := by
    rw [hfull_eq]
    have hshr1 : word (2 ^ 96) (5 + n + 5) (s2ExtSeq6 p f n) >>> 96 =
        word (2 ^ 96) (5 + n + 4) (fun k => s2ExtSeq6 p f n (1 + k)) := by
      simpa using word_shr 96 (5 + n + 5) 1 (s2ExtSeq6 p f n) (fun k _ => hext_lt k) (by omega)
    have hpad1 : word (2 ^ 96) (5 + n + 4) (fun k => s2ExtSeq6 p f n (1 + k)) =
        word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n (k + 1)) := by
      have hcong : word (2 ^ 96) (5 + n + 4) (fun k => s2ExtSeq6 p f n (1 + k)) =
          word (2 ^ 96) (5 + n + 4) (fun k => s2ExtSeq6 p f n (k + 1)) := word_congr _ _ fun k _ => by rw [Nat.add_comm 1 k]
      rw [hcong, show 5 + n + 5 = (5 + n + 4) + 1 by omega]
      exact (word_extend (2 ^ 96) (5 + n + 4) 1 (fun k => s2ExtSeq6 p f n (k + 1)) (fun k hk _ => by
        simp [s2ExtSeq6, show ¬ (k + 1 < 5) by omega, show ¬ (k + 1 < 5 + n) by omega])).symm
    rw [hshr1, hpad1, word_add]
  have hs4_eq :
      let full := (prev5 &&& ((1 <<< 480) - 1)) + (w <<< 480)
      let s2 := full + (full >>> 96)
      s2 + (s2 >>> 192) = word (2 ^ 96) (5 + n + 5)
        (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1) + (s2ExtSeq6 p f n (k + 2) + s2ExtSeq6 p f n (k + 3))) := by
    dsimp only; rw [hs2_eq]
    have hshr2 : word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1)) >>> 192 =
        word (2 ^ 96) (5 + n + 3) (fun k => s2ExtSeq6 p f n (2 + k) + s2ExtSeq6 p f n (2 + k + 1)) := by
      simpa using word_shr 96 (5 + n + 5) 2 (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1)) (fun k _ => hext2_lt k) (by omega)
    have hpad2 : word (2 ^ 96) (5 + n + 3) (fun k => s2ExtSeq6 p f n (2 + k) + s2ExtSeq6 p f n (2 + k + 1)) =
        word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n (k + 2) + s2ExtSeq6 p f n (k + 3)) := by
      have hcong : word (2 ^ 96) (5 + n + 3) (fun k => s2ExtSeq6 p f n (2 + k) + s2ExtSeq6 p f n (2 + k + 1)) =
          word (2 ^ 96) (5 + n + 3) (fun k => s2ExtSeq6 p f n (k + 2) + s2ExtSeq6 p f n (k + 3)) :=
        word_congr _ _ fun k _ => by rw [Nat.add_comm 2 k, Nat.add_assoc k 2 1]
      rw [hcong, show 5 + n + 5 = (5 + n + 3) + 2 by omega]
      exact (word_extend (2 ^ 96) (5 + n + 3) 2 _ (fun k hk _ => by
        simp [s2ExtSeq6, show ¬ (k + 2 < 5) by omega, show ¬ (k + 2 < 5 + n) by omega,
          show ¬ (k + 3 < 5) by omega, show ¬ (k + 3 < 5 + n) by omega])).symm
    rw [hshr2, hpad2, word_add]
  have hfinal_eq : slidingSum6Word96 prev5 w =
      word (2 ^ 96) (5 + n) (fun k => ∑ d ∈ range 6, s2ExtSeq6 p f n (k + d)) := by
    unfold slidingSum6Word96
    change (let full := (prev5 &&& ((1 <<< 480) - 1)) + (w <<< 480)
      let s2 := full + (full >>> 96); let s4 := s2 + (s2 >>> 192); s4 + (s2 >>> 384)) = _
    dsimp only; have hs4' := hs4_eq; dsimp only at hs4'; rw [hs4', hs2_eq]
    have hshr4 : word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1)) >>> 384 =
        word (2 ^ 96) (5 + n + 1) (fun k => s2ExtSeq6 p f n (4 + k) + s2ExtSeq6 p f n (4 + k + 1)) := by
      simpa using word_shr 96 (5 + n + 5) 4 (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1)) (fun k _ => hext2_lt k) (by omega)
    have hpad4 : word (2 ^ 96) (5 + n + 1) (fun k => s2ExtSeq6 p f n (4 + k) + s2ExtSeq6 p f n (4 + k + 1)) =
        word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n (k + 4) + s2ExtSeq6 p f n (k + 5)) := by
      have hcong : word (2 ^ 96) (5 + n + 1) (fun k => s2ExtSeq6 p f n (4 + k) + s2ExtSeq6 p f n (4 + k + 1)) =
          word (2 ^ 96) (5 + n + 1) (fun k => s2ExtSeq6 p f n (k + 4) + s2ExtSeq6 p f n (k + 5)) :=
        word_congr _ _ fun k _ => by rw [Nat.add_comm 4 k, Nat.add_assoc k 4 1]
      rw [hcong, show 5 + n + 5 = (5 + n + 1) + 4 by omega]
      exact (word_extend (2 ^ 96) (5 + n + 1) 4 _ (fun k hk _ => by
        simp [s2ExtSeq6, show ¬ (k + 4 < 5) by omega, show ¬ (k + 4 < 5 + n) by omega,
          show ¬ (k + 5 < 5) by omega, show ¬ (k + 5 < 5 + n) by omega])).symm
    rw [hshr4, hpad4, word_add]
    have hsum_eq : word (2 ^ 96) (5 + n + 5) (fun k => s2ExtSeq6 p f n k + s2ExtSeq6 p f n (k + 1) +
          (s2ExtSeq6 p f n (k + 2) + s2ExtSeq6 p f n (k + 3)) + (s2ExtSeq6 p f n (k + 4) + s2ExtSeq6 p f n (k + 5))) =
        word (2 ^ 96) (5 + n + 5) (fun k => ∑ d ∈ range 6, s2ExtSeq6 p f n (k + d)) := by
      apply word_congr; intro k _; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]; ring
    rw [hsum_eq]
    exact word_extend (2 ^ 96) (5 + n) 5 _ (fun k hk _ => Finset.sum_eq_zero fun d _ => by
      simp [s2ExtSeq6, show ¬ (k + d < 5) by omega, show ¬ (k + d < 5 + n) by omega])
  refine ⟨hfinal_eq, ?_⟩
  rw [hfinal_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, word_mod 96 (5 + n) n _ (fun k _ => hext6_lt k) (by omega)]
  exact word_congr _ _ fun i hi => (s2Sum6Window_eq_extSeq6 p f n i hi).symm

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section TelePrep
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem sliceK8To96_sound (U0 win8 : ℕ) (hU0_div4 : U0 % 4 = 0) :
    sliceK8To96 mkS2FusionCtx U0 win8 =
      word (2 ^ 96) 65536 (fun u => readFineAt 4 32 136052736 (U0 + u) win8) := by
  unfold sliceK8To96
  dsimp only
  by_cases hle1 : U0 + 65536 ≤ 136052736
  · have hble : Nat.ble (Nat.add U0 65536) 136052736 = true := by simpa [Nat.ble_eq] using hle1
    rw [hble]; simp only [↓reduceIte]
    symm; apply word_zero; intro u hu; exact readFineAt_of_lt 4 32 136052736 (U0 + u) win8 (by omega)
  · have hble1 : Nat.ble (Nat.add U0 65536) 136052736 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; exact hle1 h
    rw [hble1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hle2 : 136052736 ≤ U0
    · have hble2 : Nat.ble 136052736 U0 = true := by simpa [Nat.ble_eq] using hle2
      rw [hble2]; simp only [↓reduceIte]
      rw [sliceS4_32To96_sound _ win8]
      apply word_congr; intro u hu
      by_cases h4 : (U0 + u) % 4 = 0
      · rw [readFineAt_of_div 4 32 136052736 (U0 + u) win8 (Or.inr (Or.inr rfl)) h4 (by omega),
          ite_eq_left (by omega)]
        exact congrArg (fun k => lane 32 k win8) (by
          change (U0 - 136052736) >>> 2 + u / 4 = _; rw [Nat.shiftRight_eq_div_pow]; omega)
      · rw [readFineAt_of_not_div 4 32 136052736 (U0 + u) win8 (Or.inr (Or.inr rfl)) h4,
          ite_eq_right (by omega)]
    · have hble2 : Nat.ble 136052736 U0 = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; exact hle2 h
      rw [hble2]; simp only [Bool.false_eq_true, ↓reduceIte]
      set offL := 136052736 - U0
      have hoff_lt : offL < 65536 := by omega
      have hoff_div4 : offL % 4 = 0 := by omega
      rw [sliceS4_32To96_sound 0 win8]
      have hzero : word (2 ^ 96) offL (fun _ => 0) = 0 := word_zero _ _ (fun _ _ => rfl)
      have hsh := tele_lor_shift_word_concat 96 offL 65536 (fun _ => 0)
        (fun u => if u % 4 = 0 then lane 32 (0 + u / 4) win8 else 0) (fun _ _ => by norm_num)
      rw [hzero] at hsh
      change (word (2 ^ 96) 65536 _ <<< (96 * offL)) &&& ((1 <<< 6291456) - 1) = _
      have hlor0 : Nat.lor 0 (Nat.shiftLeft (word (2 ^ 96) 65536 (fun u => if u % 4 = 0 then lane 32 (0 + u / 4) win8 else 0)) (Nat.mul 96 offL)) =
          (word (2 ^ 96) 65536 (fun u => if u % 4 = 0 then lane 32 (0 + u / 4) win8 else 0)) <<< (96 * offL) := by
        change 0 ||| _ = _; simp
      rw [← hlor0, hsh]
      change Nat.land (word (2 ^ 96) (offL + 65536) _) ((1 <<< (96 * 65536)) - 1) = _
      rw [step_land_word_trunc 96 (offL + 65536) 65536 (by omega) _ (fun i _ => by
        split_ifs; norm_num; exact (lane_lt_pow 32 _ _).trans (by norm_num); norm_num)]
      apply word_congr; intro u hu
      split_ifs with hlt h4
      · exact (readFineAt_of_lt 4 32 136052736 (U0 + u) win8 (by omega)).symm
      · rw [readFineAt_of_div 4 32 136052736 (U0 + u) win8 (Or.inr (Or.inr rfl)) (by omega) (by omega)]
        exact congrArg (fun k => lane 32 k win8) (by omega)
      · exact (readFineAt_of_not_div 4 32 136052736 (U0 + u) win8 (Or.inr (Or.inr rfl)) (by omega)).symm

end TelePrep
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA1
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem blk_slices_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) (_hb : b < nStreamBlks) :
    let r0 := Nat.mul 65536 b
    let U0 := Nat.add jMin r0
    let idx1 := Nat.add r0 48
    let c2 := Nat.add (Nat.shiftRight r0 1) 24
    let c4 := Nat.add (Nat.shiftRight r0 2) 12
    sliceFine32To96 mkS2FusionCtx.ms32to96_16 idx1 b1.w2 =
      word (2 ^ 96) 65536 (fun u => readFineAt 1 32 (jMin - 48) (U0 + u) b1.w2) ∧
    sliceFine36To96 mkS2FusionCtx.ms36to96_16 idx1 b1.w3 =
      word (2 ^ 96) 65536 (fun u => readFineAt 1 36 (jMin - 48) (U0 + u) b1.w3) ∧
    sliceS2To96 mkS2FusionCtx c2 b2.w4 =
      word (2 ^ 96) 65536 (fun u => readFineAt 2 36 (jMin - 48) (U0 + u) b2.w4) ∧
    sliceS2To96 mkS2FusionCtx c2 b2.w5 =
      word (2 ^ 96) 65536 (fun u => readFineAt 2 36 (jMin - 48) (U0 + u) b2.w5) ∧
    sliceS4_36To96 mkS2FusionCtx.ms36to96_14 mkS2FusionCtx.msUp4 c4 b4.w6 =
      word (2 ^ 96) 65536 (fun u => readFineAt 4 36 (jMin - 48) (U0 + u) b4.w6) ∧
    sliceS4_32To96 mkS2FusionCtx.ms32to96_14 mkS2FusionCtx.msUp4 c4 b4.w7 =
      word (2 ^ 96) 65536 (fun u => readFineAt 4 32 (jMin - 48) (U0 + u) b4.w7) ∧
    sliceK8To96 mkS2FusionCtx U0 b4.w8 =
      word (2 ^ 96) 65536 (fun u => readFineAt 4 32 136052736 (U0 + u) b4.w8) := by
  intro r0 U0 idx1 c2 c4
  have hj4 : jMin % 4 = 0 := by decide
  have hj48 : 48 ≤ jMin := by decide
  have hU0_div4 : U0 % 4 = 0 := by dsimp [U0, r0]; omega
  have hr0_1 : r0 >>> 1 = 32768 * b := by
    dsimp [r0]; rw [Nat.shiftRight_eq_div_pow]; omega
  have hr0_2 : r0 >>> 2 = 16384 * b := by
    dsimp [r0]; rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sliceK8To96_sound U0 b4.w8 hU0_div4⟩
  · rw [sliceFine32To96_sound]; apply word_congr; intro u _
    rw [readFineAt_of_div 1 32 (jMin - 48) (U0 + u) b1.w2 (Or.inl rfl) (by omega) (by dsimp [U0]; omega), Nat.div_one]
    exact congrArg (fun k => lane 32 k b1.w2) (by dsimp [idx1, U0, r0]; omega)
  · rw [sliceFine36To96_sound]; apply word_congr; intro u _
    rw [readFineAt_of_div 1 36 (jMin - 48) (U0 + u) b1.w3 (Or.inl rfl) (by omega) (by dsimp [U0]; omega), Nat.div_one]
    exact congrArg (fun k => lane 36 k b1.w3) (by dsimp [idx1, U0, r0]; omega)
  · rw [sliceS2To96_sound]; apply word_congr; intro u _
    by_cases h2 : (U0 + u) % 2 = 0
    · rw [readFineAt_of_div 2 36 (jMin - 48) (U0 + u) b2.w4 (Or.inr (Or.inl rfl)) h2 (by dsimp [U0]; omega),
        ite_eq_left (by omega)]
      exact congrArg (fun k => lane 36 k b2.w4) (by dsimp [c2]; rw [hr0_1]; dsimp [U0, r0]; omega)
    · rw [readFineAt_of_not_div 2 36 (jMin - 48) (U0 + u) b2.w4 (Or.inr (Or.inl rfl)) h2, ite_eq_right (by omega)]
  · rw [sliceS2To96_sound]; apply word_congr; intro u _
    by_cases h2 : (U0 + u) % 2 = 0
    · rw [readFineAt_of_div 2 36 (jMin - 48) (U0 + u) b2.w5 (Or.inr (Or.inl rfl)) h2 (by dsimp [U0]; omega),
        ite_eq_left (by omega)]
      exact congrArg (fun k => lane 36 k b2.w5) (by dsimp [c2]; rw [hr0_1]; dsimp [U0, r0]; omega)
    · rw [readFineAt_of_not_div 2 36 (jMin - 48) (U0 + u) b2.w5 (Or.inr (Or.inl rfl)) h2, ite_eq_right (by omega)]
  · rw [sliceS4_36To96_sound]; apply word_congr; intro u _
    by_cases h4 : (U0 + u) % 4 = 0
    · rw [readFineAt_of_div 4 36 (jMin - 48) (U0 + u) b4.w6 (Or.inr (Or.inr rfl)) h4 (by dsimp [U0]; omega),
        ite_eq_left (by omega)]
      exact congrArg (fun k => lane 36 k b4.w6) (by dsimp [c4]; rw [hr0_2]; dsimp [U0, r0]; omega)
    · rw [readFineAt_of_not_div 4 36 (jMin - 48) (U0 + u) b4.w6 (Or.inr (Or.inr rfl)) h4, ite_eq_right (by omega)]
  · rw [sliceS4_32To96_sound]; apply word_congr; intro u _
    by_cases h4 : (U0 + u) % 4 = 0
    · rw [readFineAt_of_div 4 32 (jMin - 48) (U0 + u) b4.w7 (Or.inr (Or.inr rfl)) h4 (by dsimp [U0]; omega),
        ite_eq_left (by omega)]
      exact congrArg (fun k => lane 32 k b4.w7) (by dsimp [c4]; rw [hr0_2]; dsimp [U0, r0]; omega)
    · rw [readFineAt_of_not_div 4 32 (jMin - 48) (U0 + u) b4.w7 (Or.inr (Or.inr rfl)) h4, ite_eq_right (by omega)]

end TeleStepA1
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem lorRange_add (blkBits : ℕ) (f : ℕ → ℕ) :
    ∀ (a b start : ℕ),
      lorRange blkBits f start (Nat.add a b) =
        Nat.lor (lorRange blkBits f start a)
          (Nat.shiftLeft (lorRange blkBits f (Nat.add start a) b) (Nat.mul a blkBits))
  | 0, b, start => by
    rw [lorRange_zero]
    have h0b : Nat.add 0 b = b := Nat.zero_add b
    have hs0 : Nat.add start 0 = start := Nat.add_zero start
    have hm0 : Nat.mul 0 blkBits = 0 := Nat.zero_mul blkBits
    rw [h0b, hs0, hm0]
    change lorRange blkBits f start b = 0 ||| (lorRange blkBits f start b <<< 0)
    rw [Nat.shiftLeft_zero, Nat.zero_or]
  | a + 1, b, start => by
    have hsucc : Nat.add (a + 1) b = Nat.add a b + 1 := Nat.succ_add a b
    rw [hsucc, lorRange_succ, lorRange_succ]
    rw [lorRange_add blkBits f a b (Nat.add start 1)]
    rw [shiftLeft_lor_nat, shiftLeft_shiftLeft_nat]
    change f start ||| ((lorRange blkBits f (start + 1) a <<< blkBits) |||
        (lorRange blkBits f (start + 1 + a) b <<< (a * blkBits + blkBits))) =
      (f start ||| (lorRange blkBits f (start + 1) a <<< blkBits)) |||
        (lorRange blkBits f (start + (a + 1)) b <<< ((a + 1) * blkBits))
    rw [Nat.or_assoc, show start + 1 + a = start + (a + 1) by ring,
      show a * blkBits + blkBits = (a + 1) * blkBits by ring]

theorem concatTree_eq_lorRange (blkBits : ℕ) (f : ℕ → ℕ) :
    ∀ (k start n : ℕ), n ≤ 2 ^ k →
      concatTree blkBits f (k + 1) start n = lorRange blkBits f start n
  | 0, start, n, hn => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        rw [lorRange_succ, lorRange_zero]
        change f start = f start ||| (0 <<< blkBits)
        rw [Nat.zero_shiftLeft, Nat.or_zero]
      | succ m' =>
        exfalso
        have h1 : 2 ^ 0 = 1 := rfl
        rw [h1] at hn
        exact Nat.not_succ_le_zero m' (Nat.le_of_succ_le_succ hn)
  | k + 1, start, n, hn => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        rw [lorRange_succ, lorRange_zero]
        change f start = f start ||| (0 <<< blkBits)
        rw [Nat.zero_shiftLeft, Nat.or_zero]
      | succ m' =>
        rw [concatTree_step]
        dsimp only
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hmid_eq : Nat.shiftRight (m' + 2) 1 = (m' + 2) / 2 := by
          change (m' + 2) >>> 1 = (m' + 2) / 2
          rw [Nat.shiftRight_eq_div_pow, pow_one]
        have hmid_le : (m' + 2) / 2 ≤ 2 ^ k := by
          have : 2 * ((m' + 2) / 2) ≤ 2 * 2 ^ k :=
            (Nat.mul_div_le (m' + 2) 2).trans (hpow ▸ hn)
          exact Nat.le_of_mul_le_mul_left this (by norm_num)
        have hrem_le : Nat.sub (m' + 2) ((m' + 2) / 2) ≤ 2 ^ k := by
          change (m' + 2) - (m' + 2) / 2 ≤ 2 ^ k
          have hdm : 2 * ((m' + 2) / 2) + (m' + 2) % 2 = m' + 2 := Nat.div_add_mod (m' + 2) 2
          have hmod : (m' + 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
          rw [hpow] at hn
          omega
        have hsum : Nat.add ((m' + 2) / 2) (Nat.sub (m' + 2) ((m' + 2) / 2)) = m' + 2 :=
          Nat.add_sub_cancel' (Nat.div_le_self (m' + 2) 2)
        rw [hmid_eq]
        rw [concatTree_eq_lorRange blkBits f k start ((m' + 2) / 2) hmid_le]
        rw [concatTree_eq_lorRange blkBits f k (Nat.add start ((m' + 2) / 2))
          (Nat.sub (m' + 2) ((m' + 2) / 2)) hrem_le]
        rw [← lorRange_add blkBits f ((m' + 2) / 2) (Nat.sub (m' + 2) ((m' + 2) / 2)) start, hsum]

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem dsumChunk2_eq_dsum0 (w L2 X : ℕ) (hw : 0 < w)
    (hL : L2 * 2 ^ w < 2 ^ (2 * w) - 1) (hX : X < 2 ^ (2 * w * L2)) :
    dsumChunk2 w (MulCert.rep (2 * w) L2 (2 ^ w - 1)) (2 ^ (2 * w) - 1) X =
      dsum0 (2 ^ w) (2 * L2) X := by
  have h2w_step : (2 ^ (2 * w) - 1) + 1 = 2 ^ (2 * w) := by
    have : 1 ≤ 2 ^ (2 * w) := Nat.one_le_two_pow; omega
  let g (r j : ℕ) : ℕ := (X / 2 ^ (w * (2 * j + r))) % 2 ^ w
  have hg_lt (r j : ℕ) : g r j < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hX_w : X = MulCert.word (2 ^ w) (2 * L2) (fun i => HatBase.lane w i X) :=
    (word_lane_of_lt w (2 * L2) X (by rwa [show w * (2 * L2) = 2 * w * L2 by ring])).symm
  have hlane_g (r j : ℕ) : HatBase.lane w (2 * j + r) X = g r j := by
    simp only [HatBase.lane, g, Nat.shiftRight_eq_div_pow]
  have hX_reg : X = MulCert.word (2 ^ (2 * w)) L2 (fun j => g 0 j + 2 ^ w * g 1 j) := by
    have hreg := MulCert.regroup w 2 L2 (fun r j => g r j)
    rw [show w * 2 = 2 * w by ring] at hreg
    have h1 : MulCert.word (2 ^ w) (2 * L2) (fun i => HatBase.lane w i X) =
        MulCert.word (2 ^ w) (2 * L2) (fun i => g (i % 2) (i / 2)) := by
      apply MulCert.word_congr; intro i _
      have hi : 2 * (i / 2) + i % 2 = i := by omega
      rw [← hlane_g, hi]
    rw [hX_w, h1, hreg]
    apply MulCert.word_congr; intro j _
    simp only [MulCert.word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, mul_one, pow_one, mul_comm (g 1 j) (2 ^ w)]
  have he_eq : Nat.land X (MulCert.rep (2 * w) L2 (2 ^ w - 1)) =
      MulCert.word (2 ^ (2 * w)) L2 (g 0) := by
    refine land_rep_2w_a5 w L2 X (g 0) hw (fun j _ => hg_lt 0 j) (fun j hj r hr => ?_)
    have hbit := MulCert.bit_word (w := w) (n := 2 * L2) (h := fun i => HatBase.lane w i X)
      (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos w)) (i := 2 * j) (by omega) hr
    rw [← hX_w] at hbit
    have hg0 : HatBase.lane w (2 * j) X = g 0 j := by simpa using hlane_g 0 j
    rw [show 2 * w * j + r = w * (2 * j) + r by ring, hbit, hg0]
  have ho_eq : Nat.sub X (Nat.land X (MulCert.rep (2 * w) L2 (2 ^ w - 1))) =
      2 ^ w * MulCert.word (2 ^ (2 * w)) L2 (g 1) := by
    rw [he_eq]
    change X - MulCert.word (2 ^ (2 * w)) L2 (g 0) = _
    apply Nat.sub_eq_of_eq_add
    rw [hX_reg, MulCert.word_mul_left, MulCert.word_add]
    apply MulCert.word_congr; intro j _; ring
  set S0 := ∑ j ∈ range L2, g 0 j
  set S1 := ∑ j ∈ range L2, g 1 j
  have hS0_lt : S0 < 2 ^ (2 * w) - 1 :=
    (Finset.sum_le_sum (fun j _ => (hg_lt 0 j).le)).trans_lt (by simpa using hL)
  have hS1_lt : S1 < 2 ^ (2 * w) - 1 :=
    (Finset.sum_le_sum (fun j _ => (hg_lt 1 j).le)).trans_lt (by simpa using hL)
  obtain ⟨z0, hz0⟩ := word_eq_total_add_mul (2 ^ (2 * w) - 1) L2 (g 0)
  obtain ⟨z1, hz1⟩ := word_eq_total_add_mul (2 ^ (2 * w) - 1) L2 (g 1)
  rw [h2w_step] at hz0 hz1
  have hs0 : Nat.mod (MulCert.word (2 ^ (2 * w)) L2 (g 0)) (2 ^ (2 * w) - 1) = S0 := by
    change MulCert.word (2 ^ (2 * w)) L2 (g 0) % (2 ^ (2 * w) - 1) = S0
    rw [hz0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS0_lt]
  set lo := S1 % 2 ^ w
  set hi := S1 / 2 ^ w
  have hlo_lt : lo < 2 ^ w := Nat.mod_lt S1 (Nat.two_pow_pos w)
  have h2w_sq : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
  have hhi_lt : hi < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [← h2w_sq]; omega)
  have hS1_dm : lo + 2 ^ w * hi = S1 := by
    dsimp [lo, hi]; rw [add_comm]; exact Nat.div_add_mod S1 (2 ^ w)
  have hrot_lt : hi + 2 ^ w * lo < 2 ^ (2 * w) - 1 := by
    rw [h2w_sq] at hS1_lt ⊢
    exact rot_lt_sub_one (2 ^ w) lo hi (Nat.two_pow_pos w) hlo_lt hhi_lt (hS1_dm.symm ▸ hS1_lt)
  have hr1 : Nat.mod (2 ^ w * MulCert.word (2 ^ (2 * w)) L2 (g 1)) (2 ^ (2 * w) - 1) =
      hi + 2 ^ w * lo := by
    change (2 ^ w * MulCert.word (2 ^ (2 * w)) L2 (g 1)) % (2 ^ (2 * w) - 1) = hi + 2 ^ w * lo
    have hmul_eq : 2 ^ w * MulCert.word (2 ^ (2 * w)) L2 (g 1) =
        (hi + 2 ^ w * lo) + (2 ^ (2 * w) - 1) * (hi + 2 ^ w * z1) := by
      have h2w1 : (2 ^ (2 * w) - 1) * hi + hi = 2 ^ (2 * w) * hi := by
        calc (2 ^ (2 * w) - 1) * hi + hi = ((2 ^ (2 * w) - 1) + 1) * hi := by ring
          _ = 2 ^ (2 * w) * hi := by rw [h2w_step]
      rw [hz1]
      change 2 ^ w * (S1 + (2 ^ (2 * w) - 1) * z1) = _
      rw [← hS1_dm, mul_add, mul_add, ← mul_assoc, ← h2w_sq, ← h2w1]
      ring
    rw [hmul_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrot_lt]
  have hs1 : Nat.lor (Nat.shiftRight (hi + 2 ^ w * lo) w)
      (Nat.shiftLeft (Nat.land (hi + 2 ^ w * lo) (onesMask w)) w) = S1 := by
    have hshr : Nat.shiftRight (hi + 2 ^ w * lo) w = lo := by
      change (hi + 2 ^ w * lo) >>> w = lo
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt hhi_lt, zero_add]
    have hland : Nat.land (hi + 2 ^ w * lo) (onesMask w) = hi := by
      change (hi + 2 ^ w * lo) &&& onesMask w = hi
      rw [onesMask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hhi_lt]
    rw [hshr, hland, lor_shiftLeft_eq_add_a5 hlo_lt, hS1_dm]
  unfold dsumChunk2; extract_lets e o s0 r1 maskW s1
  have hs0' : s0 = S0 := by change (e.mod _) = S0; change ((X.land _).mod _) = S0; rw [he_eq]; exact hs0
  have hr1' : r1 = hi + 2 ^ w * lo := by change (o.mod _) = _; change ((X.sub (X.land _)).mod _) = _; rw [ho_eq]; exact hr1
  have hs1' : s1 = S1 := by change ((r1.shiftRight w).lor ((r1.land (onesMask w)).shiftLeft w)) = S1; rw [hr1']; exact hs1
  change s0 + s1 = dsum0 (2 ^ w) (2 * L2) X; rw [hs0', hs1']
  rw [dsum0_eq_sum]
  have hpart : ∀ n : ℕ, ∑ k ∈ range (2 * n), (X / (2 ^ w) ^ k) % 2 ^ w =
      (∑ j ∈ range n, g 0 j) + (∑ j ∈ range n, g 1 j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_add, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, g, ← pow_mul]
      ring
  exact (hpart L2).symm

theorem dsumChunk2_eq_dsumChunk4 (w L4 X : ℕ) (hw : 0 < w)
    (hL2 : (2 * L4) * 2 ^ w < 2 ^ (2 * w) - 1)
    (hL4 : L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1)
    (hX : X < 2 ^ (4 * w * L4)) :
    dsumChunk2 w (MulCert.rep (2 * w) (2 * L4) (2 ^ w - 1)) (2 ^ (2 * w) - 1) X =
      dsumChunk4 w (MulCert.rep (4 * w) L4 ((1 <<< w) - 1)) ((1 <<< (4 * w)) - 1) X := by
  rw [dsumChunk2_eq_dsum0 w (2 * L4) X hw hL2 (by rwa [show 2 * w * (2 * L4) = 4 * w * L4 by ring]),
    dsumChunk4_eq w L4 X hw hL4 hX, show 2 * (2 * L4) = 4 * L4 by ring]

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem packRange_land (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ)
    (hf : ∀ x, f (Nat.land x (onesMask blkSrcBits)) = f x) :
    ∀ (a m x : ℕ), a ≤ m →
      packRange blkSrcBits blkDstBits f a (Nat.land x (onesMask (Nat.mul m blkSrcBits))) =
        packRange blkSrcBits blkDstBits f a x
  | 0, _, _, _ => rfl
  | a + 1, m, x, ham => by
    rw [packRange_succ, packRange_succ]
    have h1 : f (Nat.land x (onesMask (Nat.mul m blkSrcBits))) = f x := by
      rw [← hf (Nat.land x (onesMask (Nat.mul m blkSrcBits))),
        land_onesMask_idem x blkSrcBits (Nat.mul m blkSrcBits) (Nat.le_mul_of_pos_left _ (by omega)), hf]
    have hsplit : Nat.mul m blkSrcBits = blkSrcBits + Nat.mul (m - 1) blkSrcBits := by
      change m * blkSrcBits = blkSrcBits + (m - 1) * blkSrcBits
      cases m with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]; ring
    have h2 : Nat.shiftRight (Nat.land x (onesMask (Nat.mul m blkSrcBits))) blkSrcBits =
        Nat.land (Nat.shiftRight x blkSrcBits) (onesMask (Nat.mul (m - 1) blkSrcBits)) := by
      rw [hsplit]; exact shr_land_onesMask x blkSrcBits (Nat.mul (m - 1) blkSrcBits)
    rw [h1, h2, packRange_land blkSrcBits blkDstBits f hf a (m - 1) _ (by omega)]

theorem packRange_add (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) :
    ∀ (a b x : ℕ),
      packRange blkSrcBits blkDstBits f (Nat.add a b) x =
        ((packRange blkSrcBits blkDstBits f a x).1 &&
          (packRange blkSrcBits blkDstBits f b (Nat.shiftRight x (Nat.mul a blkSrcBits))).1,
         Nat.lor (packRange blkSrcBits blkDstBits f a x).2
          (Nat.shiftLeft (packRange blkSrcBits blkDstBits f b (Nat.shiftRight x (Nat.mul a blkSrcBits))).2
            (Nat.mul a blkDstBits)))
  | 0, b, x => by
    rw [packRange_zero, show Nat.add 0 b = b from Nat.zero_add b,
      show Nat.mul 0 blkSrcBits = 0 from Nat.zero_mul _,
      show Nat.mul 0 blkDstBits = 0 from Nat.zero_mul _,
      show Nat.shiftRight x 0 = x from Nat.shiftRight_zero, Bool.true_and]
    apply Prod.ext
    · rfl
    · change (packRange blkSrcBits blkDstBits f b x).2 =
        0 ||| ((packRange blkSrcBits blkDstBits f b x).2 <<< 0)
      rw [Nat.shiftLeft_zero, Nat.zero_or]
  | a + 1, b, x => by
    rw [show Nat.add (a + 1) b = Nat.add a b + 1 from Nat.succ_add a b,
      packRange_succ, packRange_succ,
      packRange_add blkSrcBits blkDstBits f a b (Nat.shiftRight x blkSrcBits),
      shiftRight_shiftRight_nat, shiftLeft_lor_nat, shiftLeft_shiftLeft_nat,
      show Nat.add blkSrcBits (Nat.mul a blkSrcBits) = Nat.mul (a + 1) blkSrcBits by
        change blkSrcBits + a * blkSrcBits = (a + 1) * blkSrcBits; ring,
      show Nat.add (Nat.mul a blkDstBits) blkDstBits = Nat.mul (a + 1) blkDstBits by
        change a * blkDstBits + blkDstBits = (a + 1) * blkDstBits; ring]
    apply Prod.ext
    · exact (Bool.and_assoc _ _ _).symm
    · exact (Nat.or_assoc _ _ _).symm

theorem packWin16TreeAux_eq_range (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ)
    (hf : ∀ x, f (Nat.land x (onesMask blkSrcBits)) = f x) :
    ∀ (k n x : ℕ), n ≤ 2 ^ k →
      packWin16TreeAux blkSrcBits blkDstBits f (k + 1) n x = packRange blkSrcBits blkDstBits f n x
  | 0, n, x, hn => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        rw [packWin16TreeAux_one, packRange_succ, packRange_zero, Bool.and_true]
        apply Prod.ext
        · rfl
        · change (f x).2 = (f x).2 ||| (0 <<< blkDstBits)
          rw [Nat.zero_shiftLeft, Nat.or_zero]
      | succ m' => exfalso; have h1 : 2 ^ 0 = 1 := rfl; rw [h1] at hn; omega
  | k + 1, n, x, hn => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        rw [packWin16TreeAux_one, packRange_succ, packRange_zero, Bool.and_true]
        apply Prod.ext
        · rfl
        · change (f x).2 = (f x).2 ||| (0 <<< blkDstBits)
          rw [Nat.zero_shiftLeft, Nat.or_zero]
      | succ m' =>
        rw [packWin16TreeAux_step]; dsimp only
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hmid_eq : Nat.shiftRight (m' + 2) 1 = (m' + 2) / 2 := by
          change (m' + 2) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_one]
        have hmid_le : (m' + 2) / 2 ≤ 2 ^ k := by rw [hpow] at hn; omega
        have hrem_le : Nat.sub (m' + 2) ((m' + 2) / 2) ≤ 2 ^ k := by
          change (m' + 2) - (m' + 2) / 2 ≤ 2 ^ k; rw [hpow] at hn; omega
        have hsum : Nat.add ((m' + 2) / 2) (Nat.sub (m' + 2) ((m' + 2) / 2)) = m' + 2 := by
          change (m' + 2) / 2 + ((m' + 2) - (m' + 2) / 2) = m' + 2; omega
        rw [hmid_eq,
          packWin16TreeAux_eq_range blkSrcBits blkDstBits f hf k ((m' + 2) / 2) _ hmid_le,
          packWin16TreeAux_eq_range blkSrcBits blkDstBits f hf k (Nat.sub (m' + 2) ((m' + 2) / 2)) _ hrem_le,
          packRange_land blkSrcBits blkDstBits f hf ((m' + 2) / 2) ((m' + 2) / 2) x (le_refl _),
          ← packRange_add blkSrcBits blkDstBits f ((m' + 2) / 2) (Nat.sub (m' + 2) ((m' + 2) / 2)) x,
          hsum]

theorem packWin16Aux_eq_range (wSrc wDst pShift : ℕ) (isCeil : Bool) (ms : List ℕ)
    (addM maskLo maskHi topM blkSrcBits blkDstBits : ℕ) :
    ∀ (rem xRem shDst : ℕ) (okAcc : Bool) (acc : ℕ),
      packWin16Aux wSrc wDst pShift isCeil ms addM maskLo maskHi topM (onesMask blkSrcBits)
        blkSrcBits blkDstBits rem xRem shDst okAcc acc =
      let r := packRange blkSrcBits blkDstBits
        (fun s => packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM (Nat.land s (onesMask blkSrcBits)))
        rem xRem
      (okAcc && r.1, Nat.lor acc (Nat.shiftLeft r.2 shDst))
  | 0, _, shDst, okAcc, acc => by
    unfold packWin16Aux; rw [packRange_zero]; dsimp only
    rw [Bool.and_true]
    change (okAcc, acc) = (okAcc, acc ||| (0 <<< shDst))
    rw [Nat.zero_shiftLeft, Nat.or_zero]
  | rem + 1, xRem, shDst, okAcc, acc => by
    unfold packWin16Aux; rw [packRange_succ]; dsimp only
    rw [packWin16Aux_eq_range wSrc wDst pShift isCeil ms addM maskLo maskHi topM blkSrcBits blkDstBits
      rem (Nat.shiftRight xRem blkSrcBits) (Nat.add shDst blkDstBits)]
    dsimp only
    rw [shiftLeft_lor_nat, shiftLeft_shiftLeft_nat,
      show Nat.add shDst blkDstBits = Nat.add blkDstBits shDst from Nat.add_comm shDst blkDstBits]
    apply Prod.ext
    · exact Bool.and_assoc _ _ _
    · exact Nat.or_assoc _ _ _

theorem packBlk16_id_36 (addM maskLo topM slice : ℕ)
    (hs : slice < 2 ^ (Nat.mul 36 65536)) :
    packBlk16 36 36 0 false (MulCert.mkMasks 36 36 16 0) addM maskLo
      (FusionBridge.rep2T 36 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub 36 36)) 1) 36))
      topM slice = (true, slice) := by
  have hmhi : FusionBridge.rep2T 36 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub 36 36)) 1) 36) = 0 := by
    rw [show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub 36 36)) 1) 36 = 0 from rfl]
    exact rep2T_zero_a7 16 36
  have hexp : Nat.mul 36 65536 = 36 * 2 ^ 16 := by change 36 * 65536 = 36 * 2 ^ 16; norm_num
  have hcomp : MulCert.compactM 36 36 16 (MulCert.mkMasks 36 36 16 0) slice = slice :=
    compWidthId 36 16 (by norm_num) slice (by rw [← hexp]; exact hs)
  unfold packBlk16; dsimp only
  rw [hmhi, show (false && !Nat.beq 0 0) = false from rfl, show Nat.beq 0 0 = true from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hcomp]
  change (true && Nat.beq (Nat.land slice 0) 0, slice) = (true, slice)
  rw [show Nat.land slice 0 = 0 from Nat.and_zero slice]; rfl

theorem packRange_id (B : ℕ) :
    ∀ (n x : ℕ), packRange B B (fun s => (true, Nat.land s (onesMask B))) n x =
      (true, Nat.land x (onesMask (n * B)))
  | 0, x => by
    rw [packRange_zero, Nat.zero_mul]
    change (true, 0) = (true, x &&& onesMask 0)
    rw [onesMask_eq, pow_zero, Nat.sub_self, Nat.and_zero]
  | n + 1, x => by
    rw [packRange_succ, packRange_id B n (Nat.shiftRight x B), Bool.true_and]
    apply Prod.ext
    · rfl
    · apply Nat.eq_of_testBit_eq
      intro p
      change ((x &&& onesMask B) ||| (((x >>> B) &&& onesMask (n * B)) <<< B)).testBit p =
        (x &&& onesMask ((n + 1) * B)).testBit p
      rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.testBit_and, onesMask_eq, onesMask_eq, onesMask_eq,
        Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      by_cases hp : p < B
      · rw [decide_eq_true hp, decide_eq_false (Nat.not_le.mpr hp),
          decide_eq_true (show p < (n + 1) * B by nlinarith),
          Bool.and_true, Bool.false_and, Bool.or_false]
      · have hge : B ≤ p := Nat.le_of_not_lt hp
        have hpe : B + (p - B) = p := Nat.add_sub_cancel' hge
        have hiff : decide (p - B < n * B) = decide (p < (n + 1) * B) := by
          by_cases h1 : p - B < n * B
          · rw [decide_eq_true h1, decide_eq_true (by rw [Nat.succ_mul]; omega)]
          · rw [decide_eq_false h1, decide_eq_false (by rw [Nat.succ_mul]; omega)]
        rw [decide_eq_false hp, decide_eq_true hge, hpe, hiff,
          Bool.and_false, Bool.false_or, Bool.true_and]

theorem packWin16_id_eq (nLanes X : ℕ) :
    packWin16 36 36 0 false nLanes X = (true, Nat.land X (onesMask (Nat.mul 36 nLanes))) := by
  unfold packWin16; simp only []
  rw [packWin16Aux_eq_range]; simp only []
  have hfn : (fun s => packBlk16 36 36 0 false (MulCert.mkMasks 36 36 16 0)
      (if Nat.beq 0 0 then 0 else FusionBridge.rep2T 36 16 (Nat.sub (Nat.shiftLeft 1 0) 1))
      (FusionBridge.rep2T 36 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 36 0)) 1))
      (FusionBridge.rep2T 36 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub 36 36)) 1) 36))
      (FusionBridge.rep2T 36 16 (Nat.shiftLeft 1 (Nat.sub 36 1)))
      (Nat.land s (onesMask (Nat.mul 36 65536)))) =
    (fun s => (true, Nat.land s (onesMask (Nat.mul 36 65536)))) := by
    funext s
    exact packBlk16_id_36 _ _ _ _ (land_onesMask_lt_a5 s (Nat.mul 36 65536))
  rw [hfn, packRange_id, Bool.true_and]
  apply Prod.ext
  · rfl
  · change Nat.land (0 ||| ((X &&& onesMask _) <<< 0)) _ = _
    rw [Nat.shiftLeft_zero, Nat.zero_or]
    have hle : Nat.mul 36 nLanes ≤ Nat.shiftRight (Nat.add nLanes 65535) 16 * Nat.mul 36 65536 := by
      change 36 * nLanes ≤ ((nLanes + 65535) >>> 16) * (36 * 65536)
      rw [Nat.shiftRight_eq_div_pow]
      have hdiv : nLanes ≤ (nLanes + 65535) / 2 ^ 16 * 65536 := by omega
      nlinarith
    exact land_onesMask_idem X _ _ hle

end BandFastA7
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand2_sqrH (cm316 cm110 : S2CertMask) (m2w110 : ℕ) (inp : S2B2In) : S2B2C4D :=
  let m0 := certPairFull 48 cm316 true inp.d0.1 inp.d0.2 inp.d0.1 inp.d0.2
  let m1 := certPairFull 48 cm316 false inp.d0.1 inp.d0.2 inp.d1.1 inp.d1.2
  let m2 := certPairFull 48 cm316 false inp.d0.1 inp.d0.2 inp.d2.1 inp.d2.2
  let m3 := certPairLo 48 cm110 m2w110 false inp.d0_s.1 inp.d0_s.2 inp.d3_s.1 inp.d3_s.2
  let m4 := certPairFull 48 cm316 true inp.d1.1 inp.d1.2 inp.d1.1 inp.d1.2
  let m5 := certPairLo 48 cm110 m2w110 false inp.d1_s.1 inp.d1_s.2 inp.d2_s.1 inp.d2_s.2
  let a1 := certAdd2D4 cm316 m0.2.2.2.1 m0.2.2.2.2 m1.2.1 m1.2.2.1
  let a2a := certAdd2D4 cm316 m4.2.1 m4.2.2.1 m1.2.2.2.1 m1.2.2.2.2
  let a2 := certAdd2D4 cm316 a2a.2.1 a2a.2.2 m2.2.1 m2.2.2.1
  let a3a := certAdd2Mask3 cm110 m4.2.2.2.1 m2.2.2.2.1
  let a3b := certAdd2Clean3 cm110 a3a.2 m3.2
  let a3 := certAdd2Clean3 cm110 a3b.2 m5.2
  { base :=
      { ok := m0.1 && m1.1 && m2.1 && m3.1 && m4.1 && m5.1 &&
          a1.1 && a2a.1 && a2.1 && a3a.1 && a3b.1 && a3.1
        c0 := m0.2.1, c1 := a1.2.1, c2 := a2.2.1, c3 := a3.2 }
    d0 := (m0.2.1, m0.2.2.1), d1 := (a1.2.1, a1.2.2), d2 := (a2.2.1, a2.2.2) }
def computeBand2_finFast (cm316 : S2CertMask) (c0 : ℕ)
    (k2 k4 : S2B2C4) (k5 : S2B2K5) : S2Band2Out :=
  let pre4 := Nat.sub winOff4 (Nat.mul 2 L2h)
  let pre5 := Nat.sub winOff5 (Nat.mul 2 L2h)
  let w4Raw := slice2ChunksW 48 L2h pre4 winLen2 k4.c2 k4.c3
  let w5Raw := slice2ChunksW 48 L2h pre5 winLen2 k5.c5_2 0
  let w4c := packWin16Tree 48 36 8 true winLen2 w4Raw
  let w5c := packWin16Tree 48 36 12 false winLen2 w5Raw
  let pq4_0 := pqWordWH 48 cm316 k4.c0
  let b4 := computeBand2_b4Fast cm316 k4 pq4_0 pre4 w4c.2
  let b5 := computeBand2_b5Fast cm316 c0 k5 pq4_0 pre5 w5c.2
  { ok2 := k2.ok && k4.ok && k5.ok && w4c.1 && w5c.1
    base2 := (b5 : ℤ) - (b4 : ℤ)
    w4 := w4c.2, w5 := w5c.2 }
def computeBand2Fast_aux (c0 c1 c2 c3 : ℕ) : S2Band2Out :=
  let cm316 := mkCertMask 48 316
  let cm110 := mkCertMask 48 110
  let cm166 := mkCertMask 48 166
  let m2w110 := repBin 96 (Nat.mul 110 R) (onesMask 48)
  let m2w166 := repBin 96 (Nat.mul 166 R) (onesMask 48)
  let in1 := mkB2In cm316 cm110 c0 c1 c2 c3
  let k2 := computeBand2_sqrH cm316 cm110 m2w110 in1
  let k4 := computeBand2_sqrH cm316 cm110 m2w110 (mkB2InFromD cm110 k2)
  let k5 := computeBand2_k5Fast cm316 cm166 m2w166
    k4.d0 k4.d1 in1.d0 in1.d1
    (mkPairD 48 cm166 k4.base.c0) (mkPairD 48 cm166 k4.base.c1) (mkPairD 48 cm166 k4.base.c2)
    (mkPairD 48 cm166 c0) (mkPairD 48 cm166 c1) (mkPairD 48 cm166 c2)
  computeBand2_finFast cm316 c0 k2.base k4.base k5

def computeBand2_k2Pack (c0 c1 c2 c3 : ℕ) : S2B2C4D :=
  let cm316 := mkCertMask 48 316
  let cm110 := mkCertMask 48 110
  let m2w110 := repBin 96 (Nat.mul 110 R) (onesMask 48)
  computeBand2_sqrH cm316 cm110 m2w110 (mkB2In cm316 cm110 c0 c1 c2 c3)

def computeBand2_k4Pack (k2 : S2B2C4D) : S2B2C4D :=
  let cm316 := mkCertMask 48 316
  let cm110 := mkCertMask 48 110
  let m2w110 := repBin 96 (Nat.mul 110 R) (onesMask 48)
  computeBand2_sqrH cm316 cm110 m2w110 (mkB2InFromD cm110 k2)

def computeBand2_finPack (c0 : ℕ) (k2ok : Bool) (k4 : S2B2C4) (k5 : S2B2K5) : S2Band2Out :=
  computeBand2_finFast (mkCertMask 48 316) c0 { ok := k2ok, c0 := 0, c1 := 0, c2 := 0, c3 := 0 } k4 k5
end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_k2Aux (h0 h1 h2 h3 h4 h5 : ℕ) : S2B1H2 :=
  let a := computeBand1_m2AAux h0 h1 h2 h3 h4 h5
  let b := computeBand1_m2BAux h1 h2 h3 h4 h5
  let lo := computeBand1_h2Lo a b
  let hi := computeBand1_h2Hi a b
  { ok := a.ok && b.ok && lo.1 && hi.1
    h0 := lo.2.1, h1 := lo.2.2.1, h2 := lo.2.2.2.1, h3 := lo.2.2.2.2.1, h4 := lo.2.2.2.2.2
    h5 := hi.2.1, h6 := hi.2.2.1, h7 := hi.2.2.2 }

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_m3AAux (h2 : S2B1H2) (h0 h1 h2_1 h3 h4 h5 : ℕ) : S2B1M3A :=
  let k04 := certPair36 400 false h2.h0 h4
  let k13 := certPair36 400 false h2.h1 h3
  let k22 := certPair36 400 false h2.h2 h2_1
  let k31 := certPair36 400 false h2.h3 h1
  let k40 := certPair36 400 false h2.h4 h0
  let k05 := certPair36 400 false h2.h0 h5
  let k14 := certPair36 400 false h2.h1 h4
  let k23 := certPair36 400 false h2.h2 h3
  { ok := k04.1 && k13.1 && k22.1 && k31.1 && k40.1 && k05.1 && k14.1 && k23.1
    k04 := k04.2, k13 := k13.2, k22 := k22.2, k31 := k31.2
    k40 := k40.2, k05 := k05.2, k14 := k14.2, k23 := k23.2 }

def computeBand1_m3BAux (h2 : S2B1H2) (h0 h1 h2_1 h3 h4 h5 : ℕ) : S2B1M3B :=
  let k32 := certPair36 400 false h2.h3 h2_1
  let k41 := certPair36 400 false h2.h4 h1
  let k50 := certPair36 400 false h2.h5 h0
  let k15 := certPair36 234 false h2.h1 h5
  let k24 := certPair36 234 false h2.h2 h4
  let k33 := certPair36 234 false h2.h3 h3
  let k42 := certPair36 234 false h2.h4 h2_1
  let k51 := certPair36 234 false h2.h5 h1
  let k60 := certPair36 234 false h2.h6 h0
  { ok := k32.1 && k41.1 && k50.1 && k15.1 && k24.1 && k33.1 && k42.1 && k51.1 && k60.1
    k32 := k32.2, k41 := k41.2, k50 := k50.2, k15 := k15.2, k24 := k24.2
    k33 := k33.2, k42 := k42.2, k51 := k51.2, k60 := k60.2 }

def computeBand1_b3Aux (h2 : S2B1H2) (h0 h1 h2_1 h3 h3_4 h3_5 pre3 w3 : ℕ) : ℕ :=
  let p2_0 := pqWordW 36 L1h h2.h0
  let p2_1 := pqWordW 36 L1h h2.h1
  let p2_2 := pqWordW 36 L1h h2.h2
  let p2_3 := pqWordW 36 L1h h2.h3
  let p1_0 := pqWordW 36 L1h h0
  let p1_1 := pqWordW 36 L1h h1
  let p1_2 := pqWordW 36 L1h h2_1
  let p1_3 := pqWordW 36 L1h h3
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

def computeBand1Aux (h0 h1 h2_1 h3 h4 h5 : ℕ) : S2Band1Out :=
  let h2 := computeBand1_k2Aux h0 h1 h2_1 h3 h4 h5
  let m3A := computeBand1_m3AAux h2 h0 h1 h2_1 h3 h4 h5
  let m3B := computeBand1_m3BAux h2 h0 h1 h2_1 h3 h4 h5
  let h3_4 := computeBand1_h3_4 m3A
  let h3_5 := computeBand1_h3_5 m3A m3B
  let h3_6 := computeBand1_h3_6 m3A m3B
  let pre2 := Nat.sub winOff2 (Nat.mul 7 L1h)
  let pre3 := Nat.sub winOff3 (Nat.mul 5 L1h)
  let w2c := packWin16 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0)
  let w3c := packWin16 36 36 0 false winLen1 (slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2)
  let b1 := Nat.shiftRight
    (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
      (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17
  let b2 := computeBand1_b2 h2 pre2 w2c.2
  let b3 := computeBand1_b3Aux h2 h0 h1 h2_1 h3 h3_4.2 h3_5.2 pre3 w3c.2
  { ok1 := h2.ok && m3A.ok && m3B.ok && h3_4.1 && h3_5.1 && h3_6.1 && w2c.1 && w3c.1
    base1 := (b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ)
    w2 := w2c.2, w3 := w3c.2 }

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1_m2A_inst : computeBand1_m2AAux h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 = computeBand1_m2A := rfl
theorem b1_m2B_inst : computeBand1_m2BAux h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 = computeBand1_m2B := rfl
theorem b1_k2_inst : computeBand1_k2Aux h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 = computeBand1_k2 := by
  unfold computeBand1_k2Aux computeBand1_k2; rw [b1_m2A_inst, b1_m2B_inst]
theorem b1_m3A_inst (h2 : S2B1H2) : computeBand1_m3AAux h2 h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 = computeBand1_m3A h2 := rfl
theorem b1_m3B_inst (h2 : S2B1H2) : computeBand1_m3BAux h2 h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 = computeBand1_m3B h2 := rfl
theorem b1_b3_inst (h2 : S2B1H2) (h3_4 h3_5 pre3 w3 : ℕ) :
    computeBand1_b3Aux h2 h1_36_0 h1_36_1 h1_36_2 h1_36_3 h3_4 h3_5 pre3 w3 = computeBand1_b3 h2 h3_4 h3_5 pre3 w3 := rfl
end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section WaveExec
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def _DBR := buildDeltaBlkReal mkS2FusionCtx computeBand1 computeBand2 computeBand4
theorem blkListSpec_append (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (off n m : ℕ) (xs ys : List ℕ)
    (hx : BlkListSpec b1 b2 b4 off n xs)
    (hy : BlkListSpec b1 b2 b4 (off + n) m ys) :
    BlkListSpec b1 b2 b4 off (n + m) (xs ++ ys) :=
  blkListSpec_append_fn (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4) off n m xs ys
    hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2

theorem _ba (off n m : ℕ) (xs ys : List ℕ)
    (hx : BlkListSpec computeBand1 computeBand2 computeBand4 off n xs)
    (hy : BlkListSpec computeBand1 computeBand2 computeBand4 (off + n) m ys) :
    BlkListSpec computeBand1 computeBand2 computeBand4 off (n + m) (xs ++ ys) :=
  blkListSpec_append computeBand1 computeBand2 computeBand4 off n m xs ys hx hy

end WaveExec
end T784G4.Stage2

end
