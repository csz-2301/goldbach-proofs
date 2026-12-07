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
section MulCertExt
open Finset T784G4.Const
open T784G4.Stage2.MulCert
theorem conv_pq_identity (f g : ℕ → ℕ) (n m : ℕ) :
    (∑ L ∈ range (n + m), MulCert.conv f g n m L =
      (∑ i ∈ range n, f i) * (∑ j ∈ range m, g j)) ∧
    (∑ L ∈ range (n + m), L * MulCert.conv f g n m L =
      (∑ i ∈ range n, i * f i) * (∑ j ∈ range m, g j) +
      (∑ i ∈ range n, f i) * (∑ j ∈ range m, j * g j)) := by
  have h1 := MulCert.word_mul 1 n m f g
  simp only [MulCert.word, one_pow, mul_one] at h1
  refine ⟨h1.symm, ?_⟩
  have hfib : ∑ p ∈ range n ×ˢ range m, (p.1 + p.2) * (f p.1 * g p.2) =
      ∑ L ∈ range (n + m), L * MulCert.conv f g n m L := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := range n ×ˢ range m) (t := range (n + m))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        omega)]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hpull : ∑ p ∈ (range n ×ˢ range m).filter (fun p => p.1 + p.2 = L),
        (p.1 + p.2) * (f p.1 * g p.2) =
        L * ∑ p ∈ (range n ×ˢ range m).filter (fun p => p.1 + p.2 = L), f p.1 * g p.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hpull]
    congr 1
    unfold MulCert.conv
    have hfilt : (range n ×ˢ range m).filter (fun p => p.1 + p.2 = L) =
        (antidiagonal L).filter (fun p => p.1 < n ∧ p.2 < m) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, HasAntidiagonal.mem_antidiagonal]
      tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases ha : p.1 < n <;> by_cases hb : p.2 < m <;> simp [ha, hb]
  rw [← hfib, Finset.sum_product]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end MulCertExt
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
theorem below_ramp_scalar_pq (f : ℕ → ℕ) (n offK U : ℕ) (hU : offK + n ≤ U - L) (hL : L ≤ U) :
    ∑ j ∈ range n, ((offK + j : ℕ) : ℝ) * (f j : ℝ) *
      T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((offK + j : ℕ) : ℝ) =
      (offK : ℝ) * ((∑ j ∈ range n, f j : ℕ) : ℝ) + ((∑ j ∈ range n, j * f j : ℕ) : ℝ) := by
  have hterm : ∀ j ∈ range n,
      ((offK + j : ℕ) : ℝ) * (f j : ℝ) *
        T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((offK + j : ℕ) : ℝ) =
      (offK : ℝ) * (f j : ℝ) + ((j * f j : ℕ) : ℝ) := by
    intro j hj
    have hj' : j < n := mem_range.mp hj
    have hle : ((offK + j : ℕ) : ℝ) ≤ (U : ℝ) - (L : ℝ) := by
      have : offK + j + L ≤ U := by omega
      have hR : ((offK + j + L : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast this
      push_cast at hR ⊢
      linarith
    have hramp : T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((offK + j : ℕ) : ℝ) = 1 := by
      unfold T784.DeMoivreJensen.ramp
      have hLpos : (0 : ℝ) < (L : ℝ) := by norm_num [L]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      have : (U : ℝ) - ((offK + j : ℕ) : ℝ) - ((U : ℝ) - (L : ℝ) - ((offK + j : ℕ) : ℝ)) = (L : ℝ) := by ring
      rw [this, div_self hLpos.ne']
    rw [hramp, mul_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  rfl

theorem chunk_pair_pq_below_ramp (fa fb : ℕ → ℕ) (na nb offK U : ℕ)
    (hU : offK + (na + nb) ≤ U - L) (hL : L ≤ U) :
    ∑ j ∈ range (na + nb), ((offK + j : ℕ) : ℝ) * (MulCert.conv fa fb na nb j : ℝ) *
      T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((offK + j : ℕ) : ℝ) =
      (offK : ℝ) * (((∑ i ∈ range na, fa i) * (∑ j ∈ range nb, fb j) : ℕ) : ℝ) +
      (((∑ i ∈ range na, i * fa i) * (∑ j ∈ range nb, fb j) +
        (∑ i ∈ range na, fa i) * (∑ j ∈ range nb, j * fb j) : ℕ) : ℝ) := by
  rw [below_ramp_scalar_pq (MulCert.conv fa fb na nb) (na + nb) offK U hU hL]
  have hpq := conv_pq_identity fa fb na nb
  rw [hpq.1, hpq.2]

end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem atomVal_ge_41 (a : Atom B) : 41 ≤ atomVal a := by
  have hlt1 : 1 < atomVal a := a.2.1
  have hcop : (atomVal a).Coprime wheel := a.2.2
  have hfin : ∀ n < 41, 1 < n → ¬ Nat.Coprime n 7420738134810 := by decide
  by_contra h
  exact hfin (atomVal a) (by omega) hlt1 hcop

theorem atomVal_le_B (a : Atom B) : atomVal a ≤ B :=
  Nat.lt_succ_iff.mp a.1.isLt

theorem atomVal_pos (a : Atom B) : 0 < atomVal a :=
  lt_of_lt_of_le (by norm_num) (atomVal_ge_41 a)

theorem atoms_apply_eq (n : ℕ) :
    T784.LogSplit.atoms B n = if 1 < n ∧ n ≤ B ∧ n.Coprime wheel then (1 : ℝ) else 0 := by
  unfold T784.LogSplit.atoms T784.LogSplit.shortFactors T784.LogSplit.rough
  change (if n ≤ B then (if n.Coprime wheel then (ArithmeticFunction.zeta : T784.LogSplit.AF) n else 0) else 0) -
      (1 : T784.LogSplit.AF) n = _
  by_cases h0 : n = 0
  · subst h0
    simp [ArithmeticFunction.one_apply, ArithmeticFunction.zeta_apply]
  · by_cases h1 : n = 1
    · subst h1
      have hB1 : 1 ≤ B := by norm_num [B]
      simp [ArithmeticFunction.one_apply, ArithmeticFunction.zeta_apply, hB1]
    · have hgt : 1 < n := by omega
      simp only [ArithmeticFunction.one_apply, ArithmeticFunction.zeta_apply, h0, h1, ite_false,
        sub_zero, hgt, true_and]
      by_cases hB : n ≤ B <;> by_cases hC : n.Coprime wheel <;> simp [hB, hC, h0]

theorem atoms_eq_sum_atom (n : ℕ) :
    T784.LogSplit.atoms B n = ∑ a : Atom B, if atomVal a = n then (1 : ℝ) else 0 := by
  rw [atoms_apply_eq]
  by_cases h : 1 < n ∧ n ≤ B ∧ n.Coprime wheel
  · rw [ite_eq_left h]
    let a0 : Atom B := ⟨⟨n, Nat.lt_succ_of_le h.2.1⟩, ⟨h.1, h.2.2⟩⟩
    rw [Finset.sum_eq_single a0]
    · simp [a0, atomVal]
    · intro b _ hne
      have hnv : atomVal b ≠ n := by
        intro heq
        apply hne
        ext
        exact heq
      simp [hnv]
    · intro hnot; exact absurd (Finset.mem_univ a0) hnot
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hne : atomVal a ≠ n := by
      intro heq
      apply h
      rw [← heq]
      exact ⟨a.2.1, atomVal_le_B a, a.2.2⟩
    simp [hne]

noncomputable def pbPMFAt (b : Atom B → ℕ) (t : Atom B → ℝ) {k : ℕ} (vec : Fin k → Atom B) (j : ℕ) : ℝ :=
  let S := ∑ i : Fin k, b (vec i)
  if S ≤ j ∧ j ≤ S + k then pbPMF (List.ofFn (fun i => t (vec i))) (j - S) else 0

theorem pbPMF_eq_zero_of_gt : ∀ (l : List ℝ) (r : ℕ), l.length < r → pbPMF l r = 0
  | [], r, hr => by simp only [List.length_nil] at hr; simp [pbPMF, Nat.ne_of_gt hr]
  | u :: us, r, hr => by
    simp only [List.length_cons] at hr
    simp only [pbPMF]
    have hr0 : r ≠ 0 := by omega
    rw [ite_eq_right hr0, pbPMF_eq_zero_of_gt us r (by omega), pbPMF_eq_zero_of_gt us (r - 1) (by omega)]
    ring

theorem pbPMFAt_cons (b : Atom B → ℕ) (t : Atom B → ℝ) {k : ℕ}
    (a : Atom B) (vec : Fin k → Atom B) (j : ℕ) :
    pbPMFAt b t (Fin.cons a vec) j =
      (1 - t a) * (if b a ≤ j then pbPMFAt b t vec (j - b a) else 0) +
      t a * (if b a + 1 ≤ j then pbPMFAt b t vec (j - (b a + 1)) else 0) := by
  unfold pbPMFAt
  dsimp only
  set S := ∑ i : Fin k, b (vec i)
  have hS : (∑ i : Fin (k + 1), b (Fin.cons (α := fun _ => Atom B) a vec i)) = b a + S := by
    rw [Fin.sum_univ_succ]; simp [S]
  have hl : List.ofFn (fun i : Fin (k + 1) => t (Fin.cons (α := fun _ => Atom B) a vec i)) =
      t a :: List.ofFn (fun i : Fin k => t (vec i)) := by
    rw [List.ofFn_succ]; simp
  rw [hS, hl]
  set ls := List.ofFn (fun i : Fin k => t (vec i))
  have hlen : ls.length = k := List.length_ofFn
  by_cases h1 : b a + S ≤ j ∧ j ≤ b a + S + (k + 1)
  · rw [ite_eq_left h1]
    simp only [pbPMF]
    have hba : b a ≤ j := by omega
    rw [ite_eq_left hba]
    have hsub1 : j - (b a + S) = (j - b a) - S := by omega
    rw [hsub1]
    have hA : (if S ≤ j - b a ∧ j - b a ≤ S + k then pbPMF ls (j - b a - S) else 0) =
        pbPMF ls (j - b a - S) := by
      by_cases hle : j - b a ≤ S + k
      · rw [ite_eq_left ⟨by omega, hle⟩]
      · rw [ite_eq_right (by omega), pbPMF_eq_zero_of_gt ls _ (by omega)]
    rw [hA]
    by_cases h0 : j - b a - S = 0
    · rw [ite_eq_left h0]
      have hB : (if b a + 1 ≤ j then
          (if S ≤ j - (b a + 1) ∧ j - (b a + 1) ≤ S + k then pbPMF ls (j - (b a + 1) - S) else 0)
          else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [hB]; ring
    · rw [ite_eq_right h0]
      have hba1 : b a + 1 ≤ j := by omega
      rw [ite_eq_left hba1]
      have hsub2 : j - b a - S - 1 = j - (b a + 1) - S := by omega
      rw [hsub2]
      have hB : (if S ≤ j - (b a + 1) ∧ j - (b a + 1) ≤ S + k then pbPMF ls (j - (b a + 1) - S) else 0) =
          pbPMF ls (j - (b a + 1) - S) := by
        rw [ite_eq_left ⟨by omega, by omega⟩]
      rw [hB]
  · rw [ite_eq_right h1]
    have hA : (if b a ≤ j then
        (if S ≤ j - b a ∧ j - b a ≤ S + k then pbPMF ls (j - b a - S) else 0) else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    have hB : (if b a + 1 ≤ j then
        (if S ≤ j - (b a + 1) ∧ j - (b a + 1) ≤ S + k then pbPMF ls (j - (b a + 1) - S) else 0)
        else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hA, hB]; ring

theorem sm_h1_split2pt (sm : SplitMap) (i : ℕ) :
    ((if i < lenB then sm.h1 i else 0 : ℕ) : ℝ) / (16 : ℝ) =
      ∑ a : Atom B, T784G4.Stage2.HatCoarsen.split2pt (sm.bin (atomVal a)) (sm.theta (atomVal a)) i := by
  by_cases hi : i < lenB
  · rw [ite_eq_left hi]
    have hs := sm.h1_spec i hi
    change ((sm.h1 i : ℝ) / (16 : ℝ)) = _
    rw [show (16 : ℝ) = (qSplit : ℝ) by norm_num [qSplit], hs]
    unfold T784G4.Stage2.HatCoarsen.split2pt
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => by split_ifs <;> first | rfl | omega)
      (Finset.sum_congr rfl fun a _ => by split_ifs <;> first | rfl | omega)
  · rw [ite_eq_right hi, Nat.cast_zero, zero_div]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hlt := sm.bin_lt (atomVal a) (atomVal_ge_41 a) (atomVal_le_B a)
    unfold T784G4.Stage2.HatCoarsen.split2pt
    have hne1 : i ≠ sm.bin (atomVal a) := by omega
    have hne2 : i ≠ sm.bin (atomVal a) + 1 := by omega
    simp [hne1, hne2]

theorem ramp_minus_delta_step (U x : ℕ) (hU6 : 6 ≤ U) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ramp (((U + 1 : ℕ) : ℝ) - δ) (L : ℝ) (x : ℝ) - ramp ((U : ℝ) - δ) (L : ℝ) (x : ℝ) =
      ((1 - δ) * (if U - 5 ≤ x ∧ x ≤ U then (1 : ℝ) else 0) +
       δ * (if U - 6 ≤ x ∧ x ≤ U - 1 then (1 : ℝ) else 0)) / 6 := by
  have hlin : ∀ (V : ℕ), 1 ≤ V → ramp ((V : ℝ) - δ) (L : ℝ) (x : ℝ) =
      (1 - δ) * T784G4.Stage2.FusionBridge.ramp6 (V : ℝ) (x : ℝ) +
      δ * T784G4.Stage2.FusionBridge.ramp6 (((V - 1 : ℕ) : ℝ)) (x : ℝ) := by
    intro V hV1
    have hVsub : ((V - 1 : ℕ) : ℝ) = (V : ℝ) - 1 := Nat.cast_sub hV1
    have hmax : ∀ (A : ℤ), max 0 ((A : ℝ) - δ - (x : ℝ)) =
        (1 - δ) * max 0 ((A : ℝ) - (x : ℝ)) + δ * max 0 (((A : ℝ) - 1) - (x : ℝ)) := by
      intro A
      by_cases hx : (x : ℤ) ≤ A - 1
      · have hxR : (x : ℝ) ≤ (A : ℝ) - 1 := by exact_mod_cast hx
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · have hxR : (A : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show A ≤ (x : ℤ) by omega)
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
    unfold ramp T784G4.Stage2.FusionBridge.ramp6 L
    rw [hVsub]
    have hm1 := hmax (V : ℤ)
    have hm2 := hmax ((V : ℤ) - 6)
    push_cast at hm1 hm2 ⊢
    have h1 : max 0 ((V : ℝ) - δ - 6 - (x : ℝ)) = max 0 (((V : ℝ) - 6) - δ - (x : ℝ)) := by
      congr 1; ring
    rw [h1, hm1, hm2]
    have h2 : (V : ℝ) - 6 - 1 - (x : ℝ) = (V : ℝ) - 1 - 6 - (x : ℝ) := by ring
    rw [h2]
    ring
  have hV1 : 1 ≤ U := by omega
  have hV2 : 1 ≤ U + 1 := by omega
  rw [hlin (U + 1) hV2, hlin U hV1]
  have hd1 := T784G4.Stage2.FusionBridge.ramp6_step_int (U : ℤ) (x : ℤ)
  have hd2 := T784G4.Stage2.FusionBridge.ramp6_step_int ((U - 1 : ℕ) : ℤ) (x : ℤ)
  have hu1 : ((U + 1 - 1 : ℕ) : ℝ) = (U : ℝ) := by
    have : U + 1 - 1 = U := by omega
    exact_mod_cast this
  rw [hu1]
  push_cast at hd1 hd2
  have hd2' : T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) -
      T784G4.Stage2.FusionBridge.ramp6 ((U - 1 : ℕ) : ℝ) (x : ℝ) =
      if U - 6 ≤ x ∧ x ≤ U - 1 then (1 : ℝ) / 6 else 0 := by
    have heq : (((U - 1 : ℕ) : ℝ) + 1) = (U : ℝ) := by
      have hcast : ((U - 1 : ℕ) : ℝ) = (U : ℝ) - 1 := Nat.cast_sub hV1
      linarith
    rw [heq] at hd2
    rw [hd2]
    by_cases hc : U - 6 ≤ x ∧ x ≤ U - 1
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  have hd1' : T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) -
      T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) =
      if U - 5 ≤ x ∧ x ≤ U then (1 : ℝ) / 6 else 0 := by
    push_cast
    rw [hd1]
    by_cases hc : U - 5 ≤ x ∧ x ≤ U
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  rw [show (1 - δ) * T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) +
      δ * T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) -
      ((1 - δ) * T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) +
       δ * T784G4.Stage2.FusionBridge.ramp6 ((U - 1 : ℕ) : ℝ) (x : ℝ)) =
      (1 - δ) * (T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) -
                 T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ)) +
      δ * (T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) -
           T784G4.Stage2.FusionBridge.ramp6 ((U - 1 : ℕ) : ℝ) (x : ℝ)) by ring]
  rw [hd1', hd2']
  split_ifs <;> ring

theorem ramp_plus_delta_step (U x : ℕ) (hU5 : 5 ≤ U) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ramp (((U + 1 : ℕ) : ℝ) + δ) (L : ℝ) (x : ℝ) - ramp ((U : ℝ) + δ) (L : ℝ) (x : ℝ) =
      ((1 - δ) * (if U - 5 ≤ x ∧ x ≤ U then (1 : ℝ) else 0) +
       δ * (if U - 4 ≤ x ∧ x ≤ U + 1 then (1 : ℝ) else 0)) / 6 := by
  have hlin : ∀ (V : ℕ), ramp ((V : ℝ) + δ) (L : ℝ) (x : ℝ) =
      (1 - δ) * T784G4.Stage2.FusionBridge.ramp6 (V : ℝ) (x : ℝ) +
      δ * T784G4.Stage2.FusionBridge.ramp6 (((V + 1 : ℕ) : ℝ)) (x : ℝ) := by
    intro V
    have hmax : ∀ (A : ℤ), max 0 ((A : ℝ) + δ - (x : ℝ)) =
        (1 - δ) * max 0 ((A : ℝ) - (x : ℝ)) + δ * max 0 (((A : ℝ) + 1) - (x : ℝ)) := by
      intro A
      by_cases hx : (x : ℤ) ≤ A
      · have hxR : (x : ℝ) ≤ (A : ℝ) := by exact_mod_cast hx
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · have hxR : (A : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (show A + 1 ≤ (x : ℤ) by omega)
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
    unfold ramp T784G4.Stage2.FusionBridge.ramp6 L
    have hm1 := hmax (V : ℤ)
    have hm2 := hmax ((V : ℤ) - 6)
    push_cast at hm1 hm2 ⊢
    have h1 : max 0 ((V : ℝ) + δ - 6 - (x : ℝ)) = max 0 (((V : ℝ) - 6) + δ - (x : ℝ)) := by
      congr 1; ring
    rw [h1, hm1, hm2]
    have h2 : (V : ℝ) - 6 + 1 - (x : ℝ) = (V : ℝ) + 1 - 6 - (x : ℝ) := by ring
    rw [h2]
    ring
  rw [hlin (U + 1), hlin U]
  have hd1 := T784G4.Stage2.FusionBridge.ramp6_step_int (U : ℤ) (x : ℤ)
  have hd2 := T784G4.Stage2.FusionBridge.ramp6_step_int ((U + 1 : ℕ) : ℤ) (x : ℤ)
  push_cast at hd1 hd2
  have hd1' : T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) -
      T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) =
      if U - 5 ≤ x ∧ x ≤ U then (1 : ℝ) / 6 else 0 := by
    push_cast
    rw [hd1]
    by_cases hc : U - 5 ≤ x ∧ x ≤ U
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  have hd2' : T784G4.Stage2.FusionBridge.ramp6 ((U + 1 + 1 : ℕ) : ℝ) (x : ℝ) -
      T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) =
      if U - 4 ≤ x ∧ x ≤ U + 1 then (1 : ℝ) / 6 else 0 := by
    push_cast
    rw [hd2]
    by_cases hc : U - 4 ≤ x ∧ x ≤ U + 1
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  rw [show (1 - δ) * T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) +
      δ * T784G4.Stage2.FusionBridge.ramp6 ((U + 1 + 1 : ℕ) : ℝ) (x : ℝ) -
      ((1 - δ) * T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ) +
       δ * T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ)) =
      (1 - δ) * (T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ) -
                 T784G4.Stage2.FusionBridge.ramp6 (U : ℝ) (x : ℝ)) +
      δ * (T784G4.Stage2.FusionBridge.ramp6 ((U + 1 + 1 : ℕ) : ℝ) (x : ℝ) -
           T784G4.Stage2.FusionBridge.ramp6 ((U + 1 : ℕ) : ℝ) (x : ℝ)) by ring]
  rw [hd1', hd2']
  split_ifs <;> ring

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section SwarFusion
open Finset
open T784G4.Stage2.FusionBridge
theorem bitMask96_word (b : ℕ) (hb : b < 16) :
    bitMask96 b = word (2 ^ 96) 65536 (fun u => if (u >>> b) % 2 = 1 then 2 ^ 96 - 1 else 0) := by
  unfold bitMask96
  set all96 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
  have hall96_eq : all96 = 2 ^ 96 - 1 := by
    change (1 <<< 96) - 1 = 2 ^ 96 - 1
    rw [Nat.one_shiftLeft]
  have hall96_lt : all96 < 2 ^ 96 := by rw [hall96_eq]; omega
  have hones : rep2T 96 b all96 = word (2 ^ 96) (2 ^ b) (fun _ => all96) := by
    rw [rep2T_eq_rep b 96 all96 (by omega) hall96_lt, rep_eq 96 (2 ^ b) all96 (by omega)]
  have hones_lt : rep2T 96 b all96 < 2 ^ (96 * 2 ^ b) := by
    rw [hones]
    exact word_lt 96 (2 ^ b) (fun _ => all96) (fun _ _ => hall96_lt)
  have hhalf : Nat.mul 96 (Nat.shiftLeft 1 b) = 96 * 2 ^ b := by
    change 96 * (1 <<< b) = 96 * 2 ^ b
    rw [Nat.one_shiftLeft]
  have hper : Nat.shiftLeft (96 * 2 ^ b) 1 = 96 * 2 ^ (b + 1) := by
    change (96 * 2 ^ b) <<< 1 = _
    rw [Nat.shiftLeft_eq, pow_one, pow_succ]
    ring
  have hperiod_word : Nat.shiftLeft (rep2T 96 b all96) (96 * 2 ^ b) =
      word (2 ^ 96) (2 ^ (b + 1)) (fun r => if r < 2 ^ b then 0 else all96) := by
    change (rep2T 96 b all96) <<< (96 * 2 ^ b) = _
    rw [Nat.shiftLeft_eq, hones, show 2 ^ (b + 1) = 2 ^ b + 2 ^ b by rw [pow_succ']; ring, word_split]
    have hz : word (2 ^ 96) (2 ^ b) (fun r => if r < 2 ^ b then 0 else all96) = 0 := by
      apply word_zero
      intro i hi; simp [hi]
    have hhi : word (2 ^ 96) (2 ^ b) (fun j => if 2 ^ b + j < 2 ^ b then 0 else all96) =
        word (2 ^ 96) (2 ^ b) (fun _ => all96) := by
      apply word_congr
      intro j _
      have : ¬ (2 ^ b + j < 2 ^ b) := by omega
      simp [this]
    rw [hz, zero_add, hhi, ← pow_mul, mul_comm]
  have hperiod_lt : Nat.shiftLeft (rep2T 96 b all96) (96 * 2 ^ b) < 2 ^ (96 * 2 ^ (b + 1)) := by
    rw [hperiod_word]
    exact word_lt 96 (2 ^ (b + 1)) _ (fun r _ => by split_ifs <;> omega)
  have hper_pos : 0 < 96 * 2 ^ (b + 1) := by positivity
  dsimp only
  rw [hhalf, hper]
  rw [rep2T_eq_rep (Nat.sub 15 b) (96 * 2 ^ (b + 1)) _ hper_pos hperiod_lt,
    rep_eq (96 * 2 ^ (b + 1)) (2 ^ (Nat.sub 15 b)) _ hper_pos, hperiod_word]
  have hreg := regroup 96 (2 ^ (b + 1)) (2 ^ (Nat.sub 15 b))
    (fun r _ => if r < 2 ^ b then 0 else all96)
  rw [← hreg]
  have hlen : 2 ^ (b + 1) * 2 ^ (Nat.sub 15 b) = 65536 := by
    rw [← pow_add, show b + 1 + Nat.sub 15 b = 16 by change b + 1 + (15 - b) = 16; omega]
    norm_num
  rw [hlen]
  apply word_congr
  intro u _
  rw [hall96_eq]
  have hbit : (u >>> b) % 2 = 1 ↔ ¬ (u % 2 ^ (b + 1) < 2 ^ b) := by
    rw [Nat.shiftRight_eq_div_pow]
    have h1 : (u / 2 ^ b) % 2 = (u % 2 ^ (b + 1)) / 2 ^ b := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [h1]
    have hlt2 : (u % 2 ^ (b + 1)) / 2 ^ b < 2 := by
      have hmod : u % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt u (Nat.two_pow_pos _)
      rw [pow_succ] at hmod
      exact Nat.div_lt_of_lt_mul hmod
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    constructor
    · intro heq hlt
      have : (u % 2 ^ (b + 1)) / 2 ^ b = 0 := Nat.div_eq_of_lt hlt
      omega
    · intro hnot
      have hge : 1 ≤ (u % 2 ^ (b + 1)) / 2 ^ b := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      omega
  by_cases h : u % 2 ^ (b + 1) < 2 ^ b
  · rw [ite_eq_left h, ite_eq_right (by intro hc; exact (hbit.mp hc) h)]
  · rw [ite_eq_right h, ite_eq_left (hbit.mpr h)]

theorem land_bitMask96_word (b : ℕ) (hb : b < 16) (f : ℕ → ℕ)
    (hf : ∀ u < 65536, f u < 2 ^ 96) :
    Nat.land (word (2 ^ 96) 65536 f) (bitMask96 b) =
      word (2 ^ 96) 65536 (fun u => if (u >>> b) % 2 = 1 then f u else 0) := by
  change (word (2 ^ 96) 65536 f) &&& (bitMask96 b) = _
  rw [bitMask96_word b hb]
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and]
  have hq : p / 96 < 65536 ∨ 65536 ≤ p / 96 := lt_or_ge _ _
  rcases hq with hlt | hge
  · have hr : p % 96 < 96 := Nat.mod_lt p (by norm_num)
    have hp : 96 * (p / 96) + p % 96 = p := Nat.div_add_mod p 96
    rw [← hp, bit_word hf hlt hr,
      bit_word (fun u _ => by split_ifs <;> omega) hlt hr,
      bit_word (fun u hu => by split_ifs; exact hf u hu; exact Nat.two_pow_pos 96) hlt hr]
    by_cases hbit : ((p / 96) >>> b) % 2 = 1
    · rw [ite_eq_left hbit, ite_eq_left hbit, Nat.testBit_two_pow_sub_one, decide_eq_true hr, Bool.and_true]
    · rw [ite_eq_right hbit, ite_eq_right hbit, Nat.zero_testBit, Bool.and_false]
  · have hp_ge : 96 * 65536 ≤ p := by omega
    have h1 : word (2 ^ 96) 65536 f < 2 ^ p :=
      (word_lt 96 65536 f hf).trans_le (Nat.pow_le_pow_right (by norm_num) hp_ge)
    have h2 : word (2 ^ 96) 65536 (fun u => if (u >>> b) % 2 = 1 then f u else 0) < 2 ^ p :=
      (word_lt 96 65536 _ (fun u hu => by split_ifs; exact hf u hu; exact Nat.two_pow_pos 96)).trans_le
        (Nat.pow_le_pow_right (by norm_num) hp_ge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Bool.false_and]

end SwarFusion
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA2
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem lor_add_mul_two_pow (a b s : ℕ) (ha : a < 2 ^ s) :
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

theorem packSeq96_sound (f : ℕ → ℕ) (startU n : ℕ) (hf : ∀ i < n, f (startU + i) < 2 ^ 96) :
    packSeq96 f startU n = word (2 ^ 96) n (fun i => f (startU + i)) := by
  induction n with
  | zero => simp [packSeq96, word]
  | succ k ih =>
    unfold packSeq96
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
    change (word (2 ^ 96) k (fun i => f (startU + i))) |||
        (f (startU + k) <<< (96 * k)) = word (2 ^ 96) (k + 1) (fun i => f (startU + i))
    have hsucc : word (2 ^ 96) (k + 1) (fun i => f (startU + i)) =
        word (2 ^ 96) k (fun i => f (startU + i)) + f (startU + k) * (2 ^ 96) ^ k := by
      simp [word, Finset.sum_range_succ]
    rw [Nat.shiftLeft_eq, hsucc, ← pow_mul]
    exact lor_add_mul_two_pow _ _ _ (word_lt 96 k _ (fun i hi => hf i (Nat.lt_succ_of_lt hi)))

theorem shiftPrevK_96_sound (k : ℕ) (hk : k ≤ 65536) (g f : ℕ → ℕ)
    (hg : ∀ i < k, g i < 2 ^ 96) (hf : ∀ i < 65536, f i < 2 ^ 96) :
    shiftPrevK_96 k (word (2 ^ 96) k g) (word (2 ^ 96) 65536 f) =
      word (2 ^ 96) 65536 (fun u => if u < k then g u else f (u - k)) := by
  unfold shiftPrevK_96
  have hlor : ∀ a b : ℕ, Nat.lor a b = a ||| b := fun _ _ => rfl
  have hland : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have hsl : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  have hsub1 : ∀ n : ℕ, Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := fun n => by
    rw [hsl, Nat.one_shiftLeft]; rfl
  rw [hlor, hland, onesMask_eq, hsl, show Nat.mul 96 k = 96 * k from rfl,
    Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
  have hsp : word (2 ^ 96) 65536 (fun u => if u < k then g u else f (u - k)) =
      word (2 ^ 96) k g + (2 ^ 96) ^ k * word (2 ^ 96) (65536 - k) f := by
    have h := word_split (2 ^ 96) k (65536 - k) (fun u => if u < k then g u else f (u - k))
    rw [show k + (65536 - k) = 65536 by omega] at h
    rw [h]
    have h1 : word (2 ^ 96) k (fun u => if u < k then g u else f (u - k)) = word (2 ^ 96) k g :=
      word_congr _ _ fun u hu => by simp [hu]
    have h2 : word (2 ^ 96) (65536 - k) (fun r => if k + r < k then g (k + r) else f (k + r - k)) =
        word (2 ^ 96) (65536 - k) f :=
      word_congr _ _ fun r _ => by
        have hnot : ¬ (k + r < k) := by omega
        simp [hnot]
    rw [h1, h2]
  have hmod : (word (2 ^ 96) 65536 f * 2 ^ (96 * k)) % 2 ^ 6291456 =
      word (2 ^ 96) (65536 - k) f * 2 ^ (96 * k) := by
    have hsp2 := word_split (2 ^ 96) (65536 - k) k f
    rw [show 65536 - k + k = 65536 by omega] at hsp2
    have hmul : (2 ^ 96) ^ (65536 - k) * word (2 ^ 96) k (fun j => f (65536 - k + j)) * 2 ^ (96 * k) =
        word (2 ^ 96) k (fun j => f (65536 - k + j)) * 2 ^ 6291456 := by
      rw [← pow_mul, mul_right_comm, ← pow_add,
        show 96 * (65536 - k) + 96 * k = 6291456 by omega, mul_comm]
    rw [hsp2, add_mul, hmul, Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    have hlt := word_lt 96 (65536 - k) f (fun i hi => hf i (by omega))
    calc word (2 ^ 96) (65536 - k) f * 2 ^ (96 * k)
        < 2 ^ (96 * (65536 - k)) * 2 ^ (96 * k) := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 6291456 := by rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  rw [hmod, hsp, ← pow_mul, mul_comm (2 ^ (96 * k))]
  exact lor_add_mul_two_pow _ _ _ (word_lt 96 k g hg)

theorem shiftNextK_96_sound (k : ℕ) (hk : k ≤ 65536) (g f : ℕ → ℕ)
    (_hg : ∀ i < k, g i < 2 ^ 96) (hf : ∀ i < 65536, f i < 2 ^ 96) :
    shiftNextK_96 k (word (2 ^ 96) k g) (word (2 ^ 96) 65536 f) =
      word (2 ^ 96) 65536 (fun u => if u + k < 65536 then f (u + k) else g (u + k - 65536)) := by
  unfold shiftNextK_96
  change ((word (2 ^ 96) 65536 f) >>> (96 * k)) ||| ((word (2 ^ 96) k g) <<< (96 * (65536 - k))) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hdiv : word (2 ^ 96) 65536 f / 2 ^ (96 * k) = word (2 ^ 96) (65536 - k) (fun u => f (k + u)) := by
    have hsp := word_split (2 ^ 96) k (65536 - k) f
    rw [show k + (65536 - k) = 65536 by omega] at hsp
    rw [hsp, ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (word_lt 96 k f (fun i hi => hf i (by omega))), zero_add]
  have hsp2 : word (2 ^ 96) 65536 (fun u => if u + k < 65536 then f (u + k) else g (u + k - 65536)) =
      word (2 ^ 96) (65536 - k) (fun u => f (k + u)) + (2 ^ 96) ^ (65536 - k) * word (2 ^ 96) k g := by
    have h := word_split (2 ^ 96) (65536 - k) k (fun u => if u + k < 65536 then f (u + k) else g (u + k - 65536))
    rw [show 65536 - k + k = 65536 by omega] at h
    rw [h]
    have h1 : word (2 ^ 96) (65536 - k) (fun u => if u + k < 65536 then f (u + k) else g (u + k - 65536)) =
        word (2 ^ 96) (65536 - k) (fun u => f (k + u)) :=
      word_congr _ _ fun u hu => by rw [ite_eq_left (by omega), add_comm]
    have h2 : word (2 ^ 96) k (fun r => if 65536 - k + r + k < 65536 then f (65536 - k + r + k) else g (65536 - k + r + k - 65536)) =
        word (2 ^ 96) k g :=
      word_congr _ _ fun r _ => by
        have hnot : ¬ (65536 - k + r + k < 65536) := by omega
        simp [hnot, show 65536 - k + r + k - 65536 = r by omega]
    rw [h1, h2]
  rw [hdiv, hsp2, ← pow_mul, mul_comm (2 ^ (96 * (65536 - k)))]
  exact lor_add_mul_two_pow _ _ _ (word_lt 96 (65536 - k) _ (fun u hu => hf (k + u) (by omega)))

end FusionSoundA2
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundC
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem nat_shiftRight_eq_div (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

theorem pqBaseTerm_odd_le (k cKVal s sh offK L : ℕ) (f : ℕ → ℕ)
    (hk8 : k ≤ 8) (hoff : 1 ≤ offK) :
    ((pqBaseTerm k cKVal s sh offK (∑ i ∈ range L, f i) (∑ i ∈ range L, i * f i) false : ℕ) : ℝ) ≤
      (cKVal : ℝ) * ∑ i ∈ range L,
        (((offK + s * i : ℕ) : ℝ) - deltaK k) * ((f i : ℝ) / ((2 ^ sh : ℕ) : ℝ)) := by
  unfold pqBaseTerm
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [nat_shiftRight_eq_div, show Nat.add sh 16 = sh + 16 from rfl]
  have hden : (0 : ℝ) < ((2 ^ (sh + 16) : ℕ) : ℝ) := by positivity
  have hfloor : (((Nat.mul cKVal (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft offK 16) (Nat.mul 2049 k))
      (∑ i ∈ range L, f i)) (Nat.shiftLeft (Nat.mul s (∑ i ∈ range L, i * f i)) 16)) / 2 ^ (sh + 16) : ℕ) : ℝ)) ≤
      ((cKVal * ((offK * 65536 - 2049 * k) * (∑ i ∈ range L, f i) + (s * (∑ i ∈ range L, i * f i)) * 65536) : ℕ) : ℝ) /
        ((2 ^ (sh + 16) : ℕ) : ℝ) := by
    rw [le_div_iff₀ hden]
    have hle : (Nat.mul cKVal (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft offK 16) (Nat.mul 2049 k))
        (∑ i ∈ range L, f i)) (Nat.shiftLeft (Nat.mul s (∑ i ∈ range L, i * f i)) 16)) / 2 ^ (sh + 16)) * 2 ^ (sh + 16) ≤
        cKVal * ((offK * 65536 - 2049 * k) * (∑ i ∈ range L, f i) + (s * (∑ i ∈ range L, i * f i)) * 65536) := by
      have h1 := Nat.div_mul_le_self
        (Nat.mul cKVal (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft offK 16) (Nat.mul 2049 k))
          (∑ i ∈ range L, f i)) (Nat.shiftLeft (Nat.mul s (∑ i ∈ range L, i * f i)) 16))) (2 ^ (sh + 16))
      simpa [Nat.shiftLeft_eq] using h1
    exact_mod_cast hle
  refine hfloor.trans ?_
  have hsub_ge : 2049 * k ≤ offK * 65536 := by omega
  have hsubR : ((offK * 65536 - 2049 * k : ℕ) : ℝ) = (offK : ℝ) * 65536 - 2049 * (k : ℝ) := by
    rw [Nat.cast_sub hsub_ge]; push_cast; ring
  have hpow : ((2 ^ (sh + 16) : ℕ) : ℝ) = ((2 ^ sh : ℕ) : ℝ) * 65536 := by
    rw [pow_add]; push_cast; norm_num
  have h2sh : ((2 ^ sh : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsubR, hpow]
  have hsum : (cKVal : ℝ) * (((offK : ℝ) * 65536 - 2049 * (k : ℝ)) * ((∑ i ∈ range L, f i : ℕ) : ℝ) +
      (s : ℝ) * ((∑ i ∈ range L, i * f i : ℕ) : ℝ) * 65536) / (((2 ^ sh : ℕ) : ℝ) * 65536) =
      (cKVal : ℝ) * ∑ i ∈ range L,
        (((offK + s * i : ℕ) : ℝ) - deltaK k) * ((f i : ℝ) / ((2 ^ sh : ℕ) : ℝ)) := by
    rw [Nat.cast_sum, Nat.cast_sum]
    simp_rw [Nat.cast_add, Nat.cast_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold deltaK eps1
    field_simp [h2sh]
    ring
  exact le_of_eq hsum

theorem pqBaseTerm_even_ge (k cKVal s sh offK L : ℕ) (f : ℕ → ℕ) :
    (cKVal : ℝ) * ∑ i ∈ range L,
        (((offK + s * i : ℕ) : ℝ) + deltaK k) * ((f i : ℝ) / ((2 ^ sh : ℕ) : ℝ)) ≤
      ((pqBaseTerm k cKVal s sh offK (∑ i ∈ range L, f i) (∑ i ∈ range L, i * f i) true : ℕ) : ℝ) := by
  unfold pqBaseTerm
  simp only [↓reduceIte]
  rw [nat_shiftRight_eq_div, show Nat.add sh 16 = sh + 16 from rfl]
  have hden : (0 : ℝ) < ((2 ^ (sh + 16) : ℕ) : ℝ) := by positivity
  have hpow : ((2 ^ (sh + 16) : ℕ) : ℝ) = ((2 ^ sh : ℕ) : ℝ) * 65536 := by
    rw [pow_add]; push_cast; norm_num
  have h2sh : ((2 ^ sh : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : (cKVal : ℝ) * ∑ i ∈ range L,
      (((offK + s * i : ℕ) : ℝ) + deltaK k) * ((f i : ℝ) / ((2 ^ sh : ℕ) : ℝ)) =
      ((cKVal * ((offK * 65536 + 2049 * k) * (∑ i ∈ range L, f i) + (s * (∑ i ∈ range L, i * f i)) * 65536) : ℕ) : ℝ) /
        ((2 ^ (sh + 16) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, hpow]
    simp_rw [Nat.cast_add, Nat.cast_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold deltaK eps1
    field_simp [h2sh]
    ring
  rw [hsum, div_le_iff₀ hden]
  set N := cKVal * ((offK * 65536 + 2049 * k) * (∑ i ∈ range L, f i) + (s * (∑ i ∈ range L, i * f i)) * 65536)
  have hceil : N ≤ ((N + (2 ^ (sh + 16) - 1)) / 2 ^ (sh + 16)) * 2 ^ (sh + 16) := by
    have hpos : 0 < 2 ^ (sh + 16) := Nat.two_pow_pos _
    have hm := Nat.div_add_mod (N + (2 ^ (sh + 16) - 1)) (2 ^ (sh + 16))
    have hlt := Nat.mod_lt (N + (2 ^ (sh + 16) - 1)) hpos
    rw [mul_comm] at hm
    omega
  have heq : Nat.mul cKVal (Nat.add (Nat.mul (Nat.add (Nat.shiftLeft offK 16) (Nat.mul 2049 k))
      (∑ i ∈ range L, f i)) (Nat.shiftLeft (Nat.mul s (∑ i ∈ range L, i * f i)) 16)) = N := by
    dsimp [N]; simp [Nat.shiftLeft_eq]
  rw [heq, show Nat.sub (Nat.shiftLeft 1 (Nat.add sh 16)) 1 = 2 ^ (sh + 16) - 1 by
    change (1 <<< (sh + 16)) - 1 = _; rw [Nat.one_shiftLeft]]
  exact_mod_cast hceil

theorem b1_k1_le (sm : SplitMap) (P1 Q1 : ℕ)
    (hP : P1 = ∑ i ∈ range lenB, sm.h1 i) (hQ : Q1 = ∑ i ∈ range lenB, i * sm.h1 i) :
    ((Nat.shiftRight (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) P1)
        (Nat.shiftLeft Q1 16))) 17 : ℕ) : ℝ) ≤ (cK 1 : ℝ) * mainK1 sm := by
  rw [nat_shiftRight_eq_div]
  have hden : (0 : ℝ) < (2 ^ 17 : ℝ) := by positivity
  have hfloor : ((105 * ((off * 65536 - 2049) * P1 + Q1 * 65536) / 2 ^ 17 : ℕ) : ℝ) ≤
      ((105 * ((off * 65536 - 2049) * P1 + Q1 * 65536) : ℕ) : ℝ) / (2 ^ 17 : ℝ) := by
    rw [le_div_iff₀ hden]
    exact_mod_cast Nat.div_mul_le_self _ (2 ^ 17)
  have heq_in : Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) P1) (Nat.shiftLeft Q1 16)) =
      105 * ((off * 65536 - 2049) * P1 + Q1 * 65536) := by simp [Nat.shiftLeft_eq]
  rw [heq_in]
  refine hfloor.trans (le_of_eq ?_)
  have hsub : 2049 ≤ off * 65536 := by decide
  rw [hP, hQ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub,
    Nat.cast_sum, Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  unfold cK commonScale mainK1 deltaK eps1
  norm_num
  ring

end BandSoundC
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_poly_mul_c0 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff i = conv (fun u => P.coeff u) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 0 i hL hi
  simpa using h

theorem b2_poly_mul_c1 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => Q.coeff u) L L (L + i) +
      conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
      conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 1 i hL hi
  simp only [show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 1 - 0 = 1 by rfl,
    show 1 - 1 = 0 by rfl] at h
  linarith

theorem b2_poly_mul_c1_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => P.coeff u) L L (L + i) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L i := by
  have h := b2_poly_mul_c1 P P L i hL hi
  have hsym : conv (fun u => P.coeff (L + u)) (fun u => P.coeff u) L L i =
      conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L i :=
    T784G4.Stage2.MulCert.conv_symm (fun u => P.coeff (L + u)) (fun u => P.coeff u) L L i
  rw [h, hsym]; ring

theorem conv_pq_sum_eq (fa fb : ℕ → ℕ) (L : ℕ) :
    (∑ j ∈ range (2 * L), conv fa fb L L j) = (∑ u ∈ range L, fa u) * (∑ v ∈ range L, fb v) ∧
    (∑ j ∈ range (2 * L), j * conv fa fb L L j) =
      (∑ u ∈ range L, fa u) * (∑ v ∈ range L, v * fb v) +
      (∑ u ∈ range L, u * fa u) * (∑ v ∈ range L, fb v) := by
  have h := conv_pq_identity fa fb L L
  rw [show L + L = 2 * L by ring] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_sum_range_2L (L : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (2 * L), f j = (∑ i ∈ range L, f i) + ∑ i ∈ range L, f (L + i) := by
  rw [show 2 * L = L + L by ring]; exact Finset.sum_range_add f L L

theorem b2_h5_sum_aux (P Q : ℕ[X]) (L pre5 : ℕ) (hL : 0 < L) :
    ∑ j ∈ range (2 * L + pre5), (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) *
        ((((P * Q).coeff j : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) =
      (∑ j ∈ range (2 * L), (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) *
        ((conv (fun u => P.coeff u) (fun u => Q.coeff u) L L j : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range L, ((((5 * off + 2 * L) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        (((conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
           conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range pre5, ((((5 * off + 4 * L) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        ((((P * Q).coeff (2 * L + i) : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) := by
  rw [Finset.sum_range_add _ (2 * L) pre5, b2_sum_range_2L L, b2_sum_range_2L L]
  have h0 : ∑ i ∈ range L, (((5 * off + 2 * i : ℕ) : ℝ) - deltaK 5) *
        ((((P * Q).coeff i : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) =
      ∑ i ∈ range L, (((5 * off + 2 * i : ℕ) : ℝ) - deltaK 5) *
        ((conv (fun u => P.coeff u) (fun u => Q.coeff u) L L i : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [b2_poly_mul_c0 P Q L i hL (Finset.mem_range.mp hi)]
  have h1 : ∑ i ∈ range L, (((5 * off + 2 * (L + i) : ℕ) : ℝ) - deltaK 5) *
        ((((P * Q).coeff (L + i) : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) =
      (∑ i ∈ range L, (((5 * off + 2 * (L + i) : ℕ) : ℝ) - deltaK 5) *
        ((conv (fun u => P.coeff u) (fun u => Q.coeff u) L L (L + i) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range L, ((((5 * off + 2 * L) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        (((conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L i +
           conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L i : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [b2_poly_mul_c1 P Q L i hL (Finset.mem_range.mp hi),
      show 5 * off + 2 * (L + i) = (5 * off + 2 * L) + 2 * i by ring]
    push_cast; ring
  have h2 : ∑ i ∈ range pre5, (((5 * off + 2 * (2 * L + i) : ℕ) : ℝ) - deltaK 5) *
        ((((P * Q).coeff (2 * L + i) : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) =
      ∑ i ∈ range pre5, ((((5 * off + 4 * L) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        ((((P * Q).coeff (2 * L + i) : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 5 * off + 2 * (2 * L + i) = 5 * off + 4 * L + 2 * i by ring]
  rw [h0, h1, h2]; ring

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2ASec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_conv_pq_sum_eq (fa fb : ℕ → ℕ) (L : ℕ) :
    (∑ j ∈ range (2 * L), conv fa fb L L j) = (∑ u ∈ range L, fa u) * (∑ v ∈ range L, fb v) ∧
    (∑ j ∈ range (2 * L), j * conv fa fb L L j) =
      (∑ u ∈ range L, fa u) * (∑ v ∈ range L, v * fb v) +
      (∑ u ∈ range L, u * fa u) * (∑ v ∈ range L, fb v) := by
  have h := conv_pq_identity fa fb L L
  rw [show L + L = 2 * L by ring] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

end Band1K2ASec
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem mainOddK_step_eq (sm : SplitMap) (k U : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hU : jMin ≤ U) :
    mainOddK sm k (U + 1) - mainOddK sm k U =
      (((1 - deltaK k) * (∑ j ∈ range (nK k),
          if U - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U
          then (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) * wK sm k j else 0) +
        deltaK k * (∑ j ∈ range (nK k),
          if U - 6 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U - 1
          then (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) * wK sm k j else 0)) / 6) := by
  have hU6 : 6 ≤ U := by
    have h6 : 6 ≤ jMin := by decide
    omega
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k ≤ 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  unfold mainOddK
  rw [← Finset.sum_sub_distrib]
  have hstep : ∀ j ∈ range (nK k),
      (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) *
        T784.DeMoivreJensen.ramp (((U + 1 : ℕ) : ℝ) - deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ) * wK sm k j -
      (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) *
        T784.DeMoivreJensen.ramp ((U : ℝ) - deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ) * wK sm k j =
      ((1 - deltaK k) * (if U - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U
        then (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) * wK sm k j else 0) +
       deltaK k * (if U - 6 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U - 1
        then (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) * wK sm k j else 0)) / 6 := by
    intro j _
    have hrm := ramp_minus_delta_step U (k * off + sK k * j) hU6 (deltaK k) hδ0 hδ1
    have hfac : ∀ a b c w : ℝ, a * b * w - a * c * w = a * (b - c) * w := fun _ _ _ _ => by ring
    rw [hfac, hrm]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem mainEvenK_step_eq (sm : SplitMap) (k U : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hU : jMin ≤ U) :
    mainEvenK sm k (U + 1) - mainEvenK sm k U =
      (((1 - deltaK k) * (∑ j ∈ range (nK k),
          if U - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U
          then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0) +
        deltaK k * (∑ j ∈ range (nK k),
          if U - 4 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U + 1
          then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0)) / 6) := by
  have hU5 : 5 ≤ U := by
    have h5 : 5 ≤ jMin := by decide
    omega
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k ≤ 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  unfold mainEvenK
  rw [← Finset.sum_sub_distrib]
  have hstep : ∀ j ∈ range (nK k),
      (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) *
        T784.DeMoivreJensen.ramp (((U + 1 : ℕ) : ℝ) + deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ) * wK sm k j -
      (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) *
        T784.DeMoivreJensen.ramp ((U : ℝ) + deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ) * wK sm k j =
      ((1 - deltaK k) * (if U - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U
        then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0) +
       deltaK k * (if U - 4 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ U + 1
        then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0)) / 6 := by
    intro j _
    have hrm := ramp_plus_delta_step U (k * off + sK k * j) hU5 (deltaK k) hδ0 hδ1
    have hfac : ∀ a b c w : ℝ, a * b * w - a * c * w = a * (b - c) * w := fun _ _ _ _ => by ring
    rw [hfac, hrm]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section TelePrep
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem tele_lor_shiftLeft_eq_add {a b k : ℕ} (ha : a < 2 ^ k) :
    Nat.lor a (Nat.shiftLeft b k) = a + 2 ^ k * b := by
  change a ||| (b <<< k) = a + 2 ^ k * b
  have hdisj : a + (b <<< k) = a ||| (b <<< k) := by
    apply Nat.eq_of_testBit_eq; intro p
    by_cases hp : p < k
    · have hb : (b <<< k).testBit p = false := by
        rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
      have hmod : (a + 2 ^ k * b) % 2 ^ k = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have hadd : (a + (b <<< k)).testBit p = a.testBit p := by
        rw [Nat.shiftLeft_eq, mul_comm]
        have t1 := congrArg (fun z : ℕ => z.testBit p) hmod
        rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and] at t1; exact t1
      rw [hadd, Nat.testBit_or, hb, Bool.or_false]
    · have hge : k ≤ p := by omega
      have ha0 : a.testBit p = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
      have hsh : a + (b <<< k) = a + 2 ^ k * b := by rw [Nat.shiftLeft_eq, mul_comm]
      have hdiv : (a + 2 ^ k * b) / 2 ^ k = b := by
        rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, add_zero]
      have hmul : (a + 2 ^ k * b).testBit p = (b <<< k).testBit p := by
        rw [Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and]
        have hp_eq : p = (p - k) + k := by omega
        conv_lhs => rw [hp_eq, ← Nat.testBit_div_two_pow, hdiv]
      rw [hsh, hmul, Nat.testBit_or, ha0, Bool.false_or]
  rw [← hdisj, Nat.shiftLeft_eq, mul_comm]

theorem tele_lor_shift_word_concat (w m n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ w) :
    Nat.lor (word (2 ^ w) m f) (Nat.shiftLeft (word (2 ^ w) n g) (Nat.mul w m)) =
      word (2 ^ w) (m + n) (fun i => if i < m then f i else g (i - m)) := by
  have hlt : word (2 ^ w) m f < 2 ^ (w * m) := by
    rw [pow_mul]; exact word_bound (2 ^ w) m f (Nat.two_pow_pos w) hf
  rw [show Nat.mul w m = w * m from rfl, tele_lor_shiftLeft_eq_add hlt, pow_mul]
  symm; rw [word_split]
  refine congrArg₂ (· + ·) (word_congr _ _ fun i hi => by rw [ite_eq_left hi]) ?_
  refine congrArg ((2 ^ w) ^ m * ·) (word_congr _ _ fun j _ => by
    rw [ite_eq_right (by omega : ¬ m + j < m), Nat.add_sub_cancel_left])

theorem lor_shiftLeft_factor (a b k : ℕ) :
    Nat.lor (Nat.shiftLeft a k) (Nat.shiftLeft b k) = Nat.shiftLeft (Nat.lor a b) k := by
  change (a <<< k) ||| (b <<< k) = (a ||| b) <<< k
  apply Nat.eq_of_testBit_eq; intro p
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases decide (k ≤ p) <;> simp

theorem shl_add_symm (a x y : ℕ) :
    Nat.shiftLeft a (x + y) = Nat.shiftLeft (Nat.shiftLeft a x) y := by
  change a <<< (x + y) = (a <<< x) <<< y; exact Nat.shiftLeft_add a x y

theorem pack5_96_word (a0 a1 a2 a3 a4 : ℕ)
    (h0 : a0 < 2 ^ 96) (h1 : a1 < 2 ^ 96) (h2 : a2 < 2 ^ 96) (h3 : a3 < 2 ^ 96) :
    pack5_96 a0 a1 a2 a3 a4 =
      word (2 ^ 96) 5 (fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) := by
  unfold pack5_96
  rw [show (384 : ℕ) = 96 + 288 by norm_num, shl_add_symm a4 96 288, lor_shiftLeft_factor,
    tele_lor_shiftLeft_eq_add h3,
    show (288 : ℕ) = 96 + 192 by norm_num, shl_add_symm _ 96 192, lor_shiftLeft_factor,
    tele_lor_shiftLeft_eq_add h2,
    show (192 : ℕ) = 96 + 96 by norm_num, shl_add_symm _ 96 96, lor_shiftLeft_factor,
    tele_lor_shiftLeft_eq_add h1,
    tele_lor_shiftLeft_eq_add h0]
  simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

end TelePrep
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem oddStep_mAt_le (sm : SplitMap) (k pSh U0 V : ℕ)
    (hk8 : k ≤ 8) (hU0_lo : jMin ≤ U0) (hVlo : U0 - 1 ≤ V) (hVhi : V ≤ U0 + 65535)
    (rf : ℕ → ℕ)
    (hrf_le : ∀ pos, U0 - 6 ≤ pos → pos ≤ V →
      if pos % sK k = 0 ∧ k * off ≤ pos ∧ (pos - k * off) / sK k < nK k
      then ((rf pos * 2 ^ pSh : ℕ) : ℝ) ≤ (fK sm k ((pos - k * off) / sK k) : ℝ)
      else rf pos = 0) :
    ((((65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d))) / 65536 : ℕ) : ℝ)) *
        ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ) ≤
      ∑ j ∈ range (nK k),
        if V - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ V
        then (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) * wK sm k j else 0 := by
  have h7U0 : 7 ≤ U0 := le_trans (by decide) hU0_lo
  have h6U0 : 6 ≤ U0 := by omega
  set mV := (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d))) / 65536
  have hfloor : ((mV : ℕ) : ℝ) ≤ ∑ d ∈ range 6, (((V - d : ℕ) : ℝ) - deltaK k) * (rf (V - d) : ℝ) := by
    have h1 := Nat.div_mul_le_self (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d))) 65536
    have hge : 2049 * k * (∑ d ∈ range 6, rf (V - d)) ≤ 65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) := by
      have hdk : 2049 * k ≤ 65536 * (V - 5) := calc 2049 * k ≤ 65536 * 1 := by omega
        _ ≤ 65536 * (V - 5) := Nat.mul_le_mul_left 65536 (by omega)
      have hs : (V - 5) * ∑ d ∈ range 6, rf (V - d) ≤ ∑ d ∈ range 6, (V - d) * rf (V - d) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d hd => by have := Finset.mem_range.mp hd; exact Nat.mul_le_mul_right _ (by omega)
      calc 2049 * k * (∑ d ∈ range 6, rf (V - d)) ≤ (65536 * (V - 5)) * (∑ d ∈ range 6, rf (V - d)) := Nat.mul_le_mul_right _ hdk
        _ = 65536 * ((V - 5) * ∑ d ∈ range 6, rf (V - d)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 65536 hs
    have hR : ((mV : ℕ) : ℝ) * 65536 ≤ 65536 * (∑ d ∈ range 6, ((V - d : ℕ) : ℝ) * (rf (V - d) : ℝ)) -
        (2049 * (k : ℝ)) * (∑ d ∈ range 6, (rf (V - d) : ℝ)) := by
      have h1' : ((mV : ℕ) : ℝ) * 65536 ≤
          ((65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d)) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum] at h1'
      simpa [Nat.cast_mul] using h1'
    have heq : ∑ d ∈ range 6, (((V - d : ℕ) : ℝ) - deltaK k) * (rf (V - d) : ℝ) =
        (65536 * (∑ d ∈ range 6, ((V - d : ℕ) : ℝ) * (rf (V - d) : ℝ)) -
          (2049 * (k : ℝ)) * (∑ d ∈ range 6, (rf (V - d) : ℝ))) / 65536 := by
      rw [sub_div, mul_div_cancel_left₀ _ (by norm_num), Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_; unfold deltaK eps1; ring
    rw [heq, le_div_iff₀ (by norm_num)]; exact hR
  have hscale : (∑ d ∈ range 6, (((V - d : ℕ) : ℝ) - deltaK k) * (rf (V - d) : ℝ)) *
        ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ) ≤
      ∑ d ∈ range 6, if (V - d) % sK k = 0 ∧ k * off ≤ V - d ∧ (V - d - k * off) / sK k < nK k
        then (((V - d : ℕ) : ℝ) - deltaK k) * wK sm k ((V - d - k * off) / sK k) else 0 := by
    rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_le_sum fun d hd => ?_
    have hd6 : d < 6 := Finset.mem_range.mp hd
    have hpos_ge : (0 : ℝ) ≤ ((V - d : ℕ) : ℝ) - deltaK k := by
      have h1 : (1 : ℝ) ≤ ((V - d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ V - d by omega)
      have h2 : deltaK k ≤ 1 := by unfold deltaK eps1; have : (k : ℝ) ≤ 8 := Nat.cast_le.mpr hk8; linarith
      linarith
    have hrfp := hrf_le (V - d) (by omega) (by omega)
    split_ifs with hc
    · rw [ite_eq_left hc] at hrfp; unfold wK
      have h2p : (rf (V - d) : ℝ) * ((2 ^ pSh : ℕ) : ℝ) ≤ (fK sm k ((V - d - k * off) / sK k) : ℝ) := by simpa [Nat.cast_mul] using hrfp
      rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2p (by positivity)) hpos_ge
    · rw [ite_eq_right hc] at hrfp; rw [hrfp]; simp
  have hbij : (∑ d ∈ range 6, if (V - d) % sK k = 0 ∧ k * off ≤ V - d ∧ (V - d - k * off) / sK k < nK k
        then (((V - d : ℕ) : ℝ) - deltaK k) * wK sm k ((V - d - k * off) / sK k) else 0) =
      ∑ j ∈ range (nK k), if V - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ V
        then (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) * wK sm k j else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hspos : 0 < sK k := by unfold sK; split_ifs <;> norm_num
    have hsdiv : sK k ∣ k * off := dvd_mul_of_dvd_right (by unfold sK off r0 R; split_ifs <;> decide) k
    refine Finset.sum_bij (fun d _ => (V - d - k * off) / sK k) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
      have heq : k * off + sK k * ((V - d - k * off) / sK k) = V - d := by
        rw [Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd.2.1) hsdiv)]; omega
      exact ⟨hd.2.2.2, by omega, by omega⟩
    · intro d1 hd1 d2 hd2 heq; simp only [Finset.mem_filter, Finset.mem_range] at hd1 hd2
      have he1 := Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd1.2.1) hsdiv)
      have he2 := Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd2.2.1) hsdiv)
      have heq' := congrArg (sK k * ·) heq; rw [he1, he2] at heq'
      have hk1 := hd1.2.2.1; have hk2 := hd2.2.2.1; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨V - (k * off + sK k * j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hsub : V - (V - (k * off + sK k * j)) = k * off + sK k * j := by omega
        rw [hsub]; exact ⟨by omega, Nat.mod_eq_zero_of_dvd (dvd_add hsdiv (dvd_mul_right _ _)), by omega,
          by rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ hspos]; exact hj.1⟩
      · have hsub : V - (V - (k * off + sK k * j)) = k * off + sK k * j := by omega
        rw [hsub, Nat.add_sub_cancel_left, Nat.mul_div_right _ hspos]
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd
      have hkoff := hd.2.2.1
      have heq : k * off + sK k * ((V - d - k * off) / sK k) = V - d := by
        rw [Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd.2.1) hsdiv)]; omega
      rw [heq]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfloor (by positivity)) (by positivity)).trans
    (hscale.trans (le_of_eq hbij))

end TeleStepA
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem evenStep_mAt_ge (sm : SplitMap) (k pSh U0 V : ℕ)
    (_hk8 : k ≤ 8) (hU0_lo : jMin ≤ U0) (hVlo : U0 ≤ V) (u : ℕ) (hVmax : V ≤ U0 + u + 1)
    (rf : ℕ → ℕ)
    (hrf_ge : ∀ pos, U0 - 5 ≤ pos → pos ≤ U0 + u + 1 →
      pos % sK k = 0 → k * off ≤ pos → (pos - k * off) / sK k < nK k →
      (fK sm k ((pos - k * off) / sK k) : ℝ) ≤ ((rf pos * 2 ^ pSh : ℕ) : ℝ)) :
    (∑ j ∈ range (nK k),
        if V - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ V
        then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0) ≤
      (((65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) / 65536 : ℕ) : ℝ) *
        ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ) := by
  have h7U0 : 7 ≤ U0 := le_trans (by decide) hU0_lo
  set mV := (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) / 65536
  have hceil : ∑ d ∈ range 6, (((V - d : ℕ) : ℝ) + deltaK k) * (rf (V - d) : ℝ) ≤ ((mV : ℕ) : ℝ) := by
    have hm := Nat.div_add_mod (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) 65536
    have hlt := Nat.mod_lt (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) (by norm_num : 0 < 65536)
    have h1 : 65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) ≤ mV * 65536 := by omega
    have hR : 65536 * (∑ d ∈ range 6, ((V - d : ℕ) : ℝ) * (rf (V - d) : ℝ)) +
        (2049 * (k : ℝ)) * (∑ d ∈ range 6, (rf (V - d) : ℝ)) ≤ ((mV : ℕ) : ℝ) * 65536 := by
      have h1' : ((65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) : ℕ) : ℝ) ≤
          ((mV : ℕ) : ℝ) * 65536 := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum] at h1'
      simpa [Nat.cast_mul] using h1'
    have heq : ∑ d ∈ range 6, (((V - d : ℕ) : ℝ) + deltaK k) * (rf (V - d) : ℝ) =
        (65536 * (∑ d ∈ range 6, ((V - d : ℕ) : ℝ) * (rf (V - d) : ℝ)) +
          (2049 * (k : ℝ)) * (∑ d ∈ range 6, (rf (V - d) : ℝ))) / 65536 := by
      rw [add_div, mul_div_cancel_left₀ _ (by norm_num), Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_; unfold deltaK eps1; ring
    rw [heq, div_le_iff₀ (by norm_num)]; exact hR
  have hbij : (∑ j ∈ range (nK k), if V - 5 ≤ k * off + sK k * j ∧ k * off + sK k * j ≤ V
        then (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) * wK sm k j else 0) =
      ∑ d ∈ range 6, if (V - d) % sK k = 0 ∧ k * off ≤ V - d ∧ (V - d - k * off) / sK k < nK k
        then (((V - d : ℕ) : ℝ) + deltaK k) * wK sm k ((V - d - k * off) / sK k) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hspos : 0 < sK k := by unfold sK; split_ifs <;> norm_num
    have hsdiv : sK k ∣ k * off := dvd_mul_of_dvd_right (by unfold sK off r0 R; split_ifs <;> decide) k
    symm; refine Finset.sum_bij (fun d _ => (V - d - k * off) / sK k) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
      have heq : k * off + sK k * ((V - d - k * off) / sK k) = V - d := by
        rw [Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd.2.1) hsdiv)]; omega
      exact ⟨hd.2.2.2, by omega, by omega⟩
    · intro d1 hd1 d2 hd2 heq; simp only [Finset.mem_filter, Finset.mem_range] at hd1 hd2
      have he1 := Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd1.2.1) hsdiv)
      have he2 := Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd2.2.1) hsdiv)
      have heq' := congrArg (sK k * ·) heq; rw [he1, he2] at heq'
      have hk1 := hd1.2.2.1; have hk2 := hd2.2.2.1; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨V - (k * off + sK k * j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hsub : V - (V - (k * off + sK k * j)) = k * off + sK k * j := by omega
        rw [hsub]; exact ⟨by omega, Nat.mod_eq_zero_of_dvd (dvd_add hsdiv (dvd_mul_right _ _)), by omega,
          by rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ hspos]; exact hj.1⟩
      · have hsub : V - (V - (k * off + sK k * j)) = k * off + sK k * j := by omega
        rw [hsub, Nat.add_sub_cancel_left, Nat.mul_div_right _ hspos]
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd
      have hkoff := hd.2.2.1
      have heq : k * off + sK k * ((V - d - k * off) / sK k) = V - d := by
        rw [Nat.mul_div_cancel' (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hd.2.1) hsdiv)]; omega
      rw [heq]
  have hscale : (∑ d ∈ range 6, if (V - d) % sK k = 0 ∧ k * off ≤ V - d ∧ (V - d - k * off) / sK k < nK k
        then (((V - d : ℕ) : ℝ) + deltaK k) * wK sm k ((V - d - k * off) / sK k) else 0) ≤
      (∑ d ∈ range 6, (((V - d : ℕ) : ℝ) + deltaK k) * (rf (V - d) : ℝ)) * ((2 ^ pSh : ℕ) : ℝ) / ((2 ^ shK k : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_le_sum fun d hd => ?_
    have hd6 : d < 6 := Finset.mem_range.mp hd
    have hpos_ge : (0 : ℝ) ≤ ((V - d : ℕ) : ℝ) + deltaK k := by unfold deltaK eps1; positivity
    split_ifs with hc
    · have hrfp := hrf_ge (V - d) (by omega) (by omega) hc.1 hc.2.1 hc.2.2; unfold wK
      have h2p : (fK sm k ((V - d - k * off) / sK k) : ℝ) ≤ (rf (V - d) : ℝ) * ((2 ^ pSh : ℕ) : ℝ) := by simpa [Nat.cast_mul] using hrfp
      rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2p (by positivity)) hpos_ge
    · positivity
  rw [hbij]; exact hscale.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hceil (by positivity)) (by positivity))

end TeleStepB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def shiftPrevK_96_fast (maskAll k prevK W : ℕ) : ℕ :=
  Nat.lor prevK (Nat.land (Nat.shiftLeft W (Nat.mul 96 k)) maskAll)

def shiftNextK_96_fast (k nextK W : ℕ) : ℕ :=
  Nat.lor (Nat.shiftRight W (Nat.mul 96 k)) (Nat.shiftLeft nextK (Nat.mul 96 (Nat.sub 65536 k)))

def shiftPrev1_96_fast (maskAll prevVal W : ℕ) : ℕ := shiftPrevK_96_fast maskAll 1 prevVal W
def shiftNext1_96_fast (nextVal W : ℕ) : ℕ := shiftNextK_96_fast 1 nextVal W

def scalarSumLenWin (s w idxBase startIdx len U subWin : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | d + 1, acc => go d (Nat.add acc (readFineWin s w idxBase startIdx subWin (Nat.sub U d)))
  go len 0

def scalarWDownWin (s w idxBase startIdx startPos subWin : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest =>
    Nat.add (Nat.mul c (readFineWin s w idxBase startIdx subWin startPos))
      (scalarWDownWin s w idxBase startIdx (Nat.sub startPos 1) subWin rest)

def swarShiftPrevWFast (maskAll : ℕ) (rf : ℕ → ℕ) (U0 W k : ℕ) : ℕ :=
  if Nat.beq k 0 then W else shiftPrevK_96_fast maskAll k (packSeq96 rf (Nat.sub U0 k) k) W

def swarShiftNextWFast (rf : ℕ → ℕ) (U0 W k : ℕ) : ℕ :=
  if Nat.beq k 0 then W else shiftNextK_96_fast k (packSeq96 rf (Nat.add U0 65536) k) W

def penEvenQ84_96Fast (maskAll s w idxBase U0 pW W cL subL cR subR : ℕ) : ℕ :=
  let s6 := Nat.land (slidingSum6Word96 pW W) maskAll
  let f6 := fun pos => scalarSumLenWin s w idxBase cL 6 pos subL
  let s12 := Nat.add s6 (shiftPrevK_96_fast maskAll 6 (packSeq96 f6 (Nat.sub U0 6) 6) s6)
  let f12 := fun pos => scalarSumLenWin s w idxBase cL 12 pos subL
  let s24 := Nat.add s12 (shiftPrevK_96_fast maskAll 12 (packSeq96 f12 (Nat.sub U0 12) 12) s12)
  let f24 := fun pos => scalarSumLenWin s w idxBase cL 24 pos subL
  let s48 := Nat.add s24 (shiftPrevK_96_fast maskAll 24 (packSeq96 f24 (Nat.sub U0 24) 24) s24)
  let f48 := fun pos => scalarSumLenWin s w idxBase cR 48 pos subR
  Nat.add (shiftNextK_96_fast 36 (packSeq96 f48 (Nat.add U0 65536) 36) s48) s48

def scalarPenOddTermFast (shPen slack s w idxBase U win : ℕ) (cs : List ℕ) : ℕ :=
  let posMin := Nat.sub U 4
  let posMax := Nat.add U 3
  let cMin := posToC s idxBase posMin
  let subW := sliceWinPos s w idxBase posMin posMax win
  let dmW := scalarWDownWin s w idxBase cMin (Nat.add U (Nat.sub s 1)) subW cs
  let scaled := Nat.mul U (Nat.add dmW slack)
  Nat.shiftRight (Nat.add scaled (onesMask shPen)) shPen

def scalarPenEvenTermFast (qCoeff shPen s w idxBase U win : ℕ) (cs : List ℕ) : ℕ :=
  let posMin := Nat.sub U 47
  let posMax := Nat.add U 36
  let cMin := posToC s idxBase posMin
  let subW := sliceWinPos s w idxBase posMin posMax win
  let dmW := scalarWDownWin s w idxBase cMin (Nat.sub (Nat.add U s) 6) subW cs
  let q84 := Nat.add (scalarSumLenWin s w idxBase cMin 48 (Nat.add U 36) subW)
    (scalarSumLenWin s w idxBase cMin 48 U subW)
  let scaled := Nat.add (Nat.mul U dmW) (Nat.mul qCoeff q84)
  Nat.shiftRight (Nat.add scaled (onesMask shPen)) shPen

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem shiftPrevK_96_fast_eq (k prevK W : ℕ) :
    shiftPrevK_96_fast mkS2FastCtx.maskAll k prevK W = shiftPrevK_96 k prevK W := rfl

theorem shiftNextK_96_fast_eq (k nextK W : ℕ) :
    shiftNextK_96_fast k nextK W = shiftNextK_96 k nextK W := rfl

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand2_sqrAux (c0 c1 c2 c3 : ℕ) : S2B2C4 :=
  let m0 := certPair48 316 true c0 c0
  let m1 := certPair48 316 false c0 c1
  let m2 := certPair48 316 false c0 c2
  let m3 := certPair48 110 false c0 c3
  let m4 := certPair48 316 true c1 c1
  let m5 := certPair48 110 false c1 c2
  let a1 := certAdd2W 48 316 m0.2.2 m1.2.1
  let a2a := certAdd2W 48 316 m4.2.1 m1.2.2
  let a2 := certAdd2W 48 316 a2a.2 m2.2.1
  let a3a := certAdd2W 48 110 m4.2.2 m2.2.2
  let a3b := certAdd2W 48 110 a3a.2 m3.2.1
  let a3 := certAdd2W 48 110 a3b.2 m5.2.1
  { ok := m0.1 && m1.1 && m2.1 && m3.1 && m4.1 && m5.1 &&
      a1.1 && a2a.1 && a2.1 && a3a.1 && a3b.1 && a3.1
    c0 := m0.2.1, c1 := a1.2, c2 := a2.2, c3 := a3.2 }
def computeBand2_k5Aux (c0 c1 c2 : ℕ) (k4 : S2B2C4) : S2B2K5 :=
  let m12 := certPair48 316 false k4.c0 c1
  let m13 := certPair48 316 false k4.c1 c0
  let m14 := certPair48 166 false k4.c0 c2
  let m15 := certPair48 166 false k4.c1 c1
  let m16 := certPair48 166 false k4.c2 c0
  let a5_1 := certAddW 48 316 m12.2.1 m13.2.1
  let a5_2a := certAddW 48 166 m12.2.2 m13.2.2
  let a5_2b := certAddW 48 166 a5_2a.2 m14.2.1
  let a5_2c := certAddW 48 166 a5_2b.2 m15.2.1
  let a5_2 := certAddW 48 166 a5_2c.2 m16.2.1
  { ok := m12.1 && m13.1 && m14.1 && m15.1 && m16.1 &&
      a5_1.1 && a5_2a.1 && a5_2b.1 && a5_2c.1 && a5_2.1
    c5_1 := a5_1.2, c5_2 := a5_2.2 }
def computeBand2_b5Aux (c0 : ℕ) (k4 : S2B2C4) (k5 : S2B2K5) (pre5 w5 : ℕ) : ℕ :=
  let pq_c40 := pqWordW 48 L2h k4.c0
  let pq_c10 := pqWordW 48 L2h c0
  let pq5_00 := pqConvPair pq_c40.1 pq_c40.2 pq_c10.1 pq_c10.2
  let pq5_1 := pqWordW 48 L2h k5.c5_1
  let pq5_2 := pqWordW 48 pre5 (Nat.land k5.c5_2 (onesMask (Nat.mul 48 pre5)))
  Nat.add
    (Nat.add
      (Nat.add (pqBaseTerm 5 168 2 25 (Nat.mul 5 off) pq5_00.1 pq5_00.2 false)
        (pqBaseTerm 5 168 2 25 (Nat.add (Nat.mul 5 off) (Nat.mul 2 L2h)) pq5_1.1 pq5_1.2 false))
      (pqBaseTerm 5 168 2 25 (Nat.add (Nat.mul 5 off) (Nat.mul 4 L2h)) pq5_2.1 pq5_2.2 false))
    (baseRamp48 5 168 2 36 12 25 false w5)
def computeBand2Aux (c0 c1 c2 c3 : ℕ) : S2Band2Out :=
  let k2 := computeBand2_sqrAux c0 c1 c2 c3
  let k4 := computeBand2_sqrAux k2.c0 k2.c1 k2.c2 k2.c3
  let k5 := computeBand2_k5Aux c0 c1 c2 k4
  let pre4 := Nat.sub winOff4 (Nat.mul 2 L2h)
  let pre5 := Nat.sub winOff5 (Nat.mul 2 L2h)
  let w4Raw := slice2ChunksW 48 L2h pre4 winLen2 k4.c2 k4.c3
  let w5Raw := slice2ChunksW 48 L2h pre5 winLen2 k5.c5_2 0
  let w4c := packWin16 48 36 8 true winLen2 w4Raw
  let w5c := packWin16 48 36 12 false winLen2 w5Raw
  let b4 := computeBand2_b4 k4 pre4 w4c.2
  let b5 := computeBand2_b5Aux c0 k4 k5 pre5 w5c.2
  { ok2 := k2.ok && k4.ok && k5.ok && w4c.1 && w5c.1
    base2 := (b5 : ℤ) - (b4 : ℤ)
    w4 := w4c.2, w5 := w5c.2 }
theorem b2_k2_inst : computeBand2_sqrAux c2h1_48_0 c2h1_48_1 c2h1_48_2 c2h1_48_3 = computeBand2_k2 := rfl
theorem b2_k4_inst (k2 : S2B2C4) : computeBand2_sqrAux k2.c0 k2.c1 k2.c2 k2.c3 = computeBand2_k4 k2 := rfl
theorem b2_k5_inst (k4 : S2B2C4) : computeBand2_k5Aux c2h1_48_0 c2h1_48_1 c2h1_48_2 k4 = computeBand2_k5 k4 := rfl
theorem b2_b5_inst (k4 : S2B2C4) (k5 : S2B2K5) (pre5 w5 : ℕ) :
    computeBand2_b5Aux c2h1_48_0 k4 k5 pre5 w5 = computeBand2_b5 k4 k5 pre5 w5 := rfl
end BandFastB2
end T784G4.Stage2

end
