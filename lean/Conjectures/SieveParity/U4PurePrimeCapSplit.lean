import Mathlib

open scoped BigOperators
namespace SieveParityDraft.PrimeCap

lemma cap (H : ℕ) (w : ℕ → ℝ) (M : ℝ) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime ∧ p<H)
    (hw : ∀ p, p.Prime → p<H → w p≤M)
    (hz : ∀ p, p.Prime → p<H → (H-p).Prime → w p=0) :
    (∑ p∈S,w p*Real.log p) ≤
      M*((∑ p∈S,Real.log p)-∑ p∈S.filter (fun p => (H-p).Prime),Real.log p) := by
  classical
  let G := S.filter (fun p => (H-p).Prime)
  have hs : G⊆S := Finset.filter_subset _ _
  have hzero : (∑ p∈G,w p*Real.log p)=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpS,hpG⟩ := Finset.mem_filter.mp hp
    rw [hz p (hS p hpS).1 (hS p hpS).2 hpG,zero_mul]
  have hsplit := Finset.sum_sdiff hs (f:=fun p => w p*Real.log p)
  have hlog : (∑ p∈S \ G,Real.log p)=(∑ p∈S,Real.log p)-∑ p∈G,Real.log p :=
    by linarith only [Finset.sum_sdiff hs (f:=fun p:ℕ => Real.log (p:ℝ))]
  calc
    (∑ p∈S,w p*Real.log p) = ∑ p∈S \ G,w p*Real.log p := by
      linarith only [hsplit,hzero]
    _ ≤ ∑ p∈S \ G,M*Real.log p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpP := hS p hpS
      exact mul_le_mul_of_nonneg_right (hw p hpP.1 hpP.2)
        (Real.log_nonneg (by exact_mod_cast hpP.1.one_le))
    _ = M*((∑ p∈S,Real.log p)-∑ p∈G,Real.log p) := by
      rw [← Finset.mul_sum,hlog]

end SieveParityDraft.PrimeCap

open SieveParityDraft.PrimeCap

theorem Conjectures.SieveParity.U4PurePrimeCapSplit : (letI := Classical.propDecidable; ∀ (H : ℕ) (w : ℕ → ℝ) (M : ℝ), Even H → 4 ≤ H → 0 ≤ M → (∀ p : ℕ, p.Prime → p < H → 0 ≤ w p ∧ w p ≤ M) → (∀ p : ℕ, p.Prime → p < H → (H - p).Prime → w p = 0) → let P := (Finset.Ioo 1 H).filter Nat.Prime; let G := P.filter (fun p => (H - p).Prime); let P_lo := P.filter (fun p => 2 * p ≤ H); let G_lo := G.filter (fun p => 2 * p ≤ H); (∑ p ∈ P, w p * Real.log (p : ℝ) ≤ M * ((∑ p ∈ P, Real.log (p : ℝ)) - ∑ p ∈ G, Real.log (p : ℝ))) ∧ (∑ p ∈ P_lo, w p * Real.log (p : ℝ) ≤ M * ((∑ p ∈ P_lo, Real.log (p : ℝ)) - ∑ p ∈ G_lo, Real.log (p : ℝ))) ∧ (∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧ ∃ b : ℕ → ℝ, (∀ d : ℕ, 1 ≤ d → d ≤ D → 0 ≤ b d) ∧ b 1 > 0 ∧ (∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, b p) ≤ ε * (∑ d ∈ Finset.Icc 1 D, b d))) := by
  classical
  simp only [Finset.filter_congr_decidable]
  intro H w M _hEven _hH _hM hw hz
  let P := (Finset.Ioo 1 H).filter Nat.Prime
  let G := P.filter (fun p => (H-p).Prime)
  let Plo := P.filter (fun p => 2*p≤H)
  let Glo := G.filter (fun p => 2*p≤H)
  have hw' : ∀ p,p.Prime → p<H → w p≤M := fun p hp hlt => (hw p hp hlt).2
  have hP : ∀ p∈P,p.Prime ∧ p<H := by
    intro p hp
    obtain ⟨hi,hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr,(Finset.mem_Ioo.mp hi).2⟩
  refine ⟨?_,?_,?_⟩
  · convert cap H w M P hP hw' hz using 1 <;> congr!
  · have hPl : ∀ p∈Plo,p.Prime ∧ p<H := by
      intro p hp
      exact hP p (Finset.mem_filter.mp hp).1
    have h := cap H w M Plo hPl hw' hz
    simp only [Plo,P,Finset.filter_filter,and_comm,and_left_comm,and_assoc] at h
    simp only [Finset.filter_filter,and_comm,and_left_comm,and_assoc]
    convert h using 1 <;> congr!
  · intro ε hε
    refine ⟨2,by decide,(fun d => if d=1 then 1 else 0),?_,by norm_num,?_⟩
    · intro d hd hD
      change 0 ≤ if d=1 then (1:ℝ) else 0
      split_ifs <;> norm_num
    · have hI : Finset.Icc 1 2=({1,2}:Finset ℕ) := by decide
      norm_num [hI]
      exact hε.le


