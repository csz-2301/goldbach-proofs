import Conjectures.Erdos.P501V2.Flypitch4.Henkin

namespace Fol

open Lhom

universe u

variable {L : Language.{u}}






lemma satisfied_of_provable (T : SentTheory L) (ψ : sentence L) (h : Fol.SentTheory.sprovable T ψ) :
    ssatisfied T ψ :=
  ssatisfied_soundness h






lemma completeness_for_inconsistent_theories (T : SentTheory L) (ψ : sentence L)
    (h_inconsis : ¬ T.is_consistent) : (Fol.SentTheory.sprovable T ψ) ↔ ssatisfied T ψ := by
  constructor
  · intro h; exact satisfied_of_provable T ψ h
  · intro _
    
    have h_prov : Fol.SentTheory.sprovable T (bd_falsum : sentence L) := by
      simp only [SentTheory.is_consistent, not_not] at h_inconsis
      exact h_inconsis
    exact sfalsumE h_prov






theorem model_existence (T : SentTheory L) :
    T.is_consistent ↔ ∃ M : Structure L, Nonempty M.carrier ∧ all_realize_sentence M T := by
  constructor
  · intro hT
    
    let M' := term_model (completion_of_henkinization_complete hT)
                         (completion_of_henkinization_is_henkin hT)
    let M : Structure L := Lhom.reduct (henkin_language_canonical_map 0) M'
    refine ⟨M, ?_, ?_⟩
    · 
      
      rw [show M.carrier = M'.carrier from Lhom.reduct_coe M']
      show Nonempty (term_model' (completion_of_henkinization hT))
      obtain ⟨C, _⟩ := completion_of_henkinization_is_henkin hT
      exact ⟨@Quotient.mk'' _ (term_setoid _) (bd_const (C bd_falsum))⟩
    · 
      exact reduct_of_complete_henkinization_models_T hT
  · intro h_ex
    
    obtain ⟨M, H_nonempty, H_sat⟩ := h_ex
    intro h_prov
    have : ssatisfied T (bd_falsum : sentence L) := ssatisfied_soundness h_prov
    exact (this H_nonempty H_sat).elim






noncomputable def nonempty_model_of_consis {T : SentTheory L} (hT : T.is_consistent) :
    Σ' M : Structure L, Nonempty M.carrier ∧ all_realize_sentence M T := by
  have := (model_existence T).mp hT
  exact ⟨this.choose, this.choose_spec.1, this.choose_spec.2⟩






theorem completeness (T : SentTheory L) (ψ : sentence L) : (Fol.SentTheory.sprovable T ψ) ↔ ssatisfied T ψ := by
  constructor
  · exact satisfied_of_provable T ψ
  · intro H
    
    by_contra h_not_prov
    have h_consis : (insert (bd_not ψ) T).is_consistent :=
      consis_not_of_not_provable h_not_prov
    
    obtain ⟨M, H_nonempty, H_sat⟩ := nonempty_model_of_consis h_consis
    
    have H_T : all_realize_sentence M T :=
      all_realize_sentence_of_subset H_sat (Set.subset_insert _ _)
    
    have H_ψ : Fol.realize_sentence M ψ := H H_nonempty H_T
    
    have H_nψ : Fol.realize_sentence M (bd_not ψ : sentence L) :=
      H_sat (Set.mem_insert _ _)
    
    simp only [realize_sentence_not] at H_nψ
    exact H_nψ H_ψ






theorem compactness {T : SentTheory L} {f : sentence L} :
    ssatisfied T f ↔ ∃ fs : Finset (sentence L),
      ssatisfied (fs : Set (sentence L)) f ∧ (fs : Set (sentence L)) ⊆ T := by
  rw [← completeness T f, theory_proof_compactness_iff]
  constructor
  · rintro ⟨Γ, hΓ, hΓ_sub⟩
    
    exact ⟨Γ, (completeness (Γ : Set (sentence L)) f).mp hΓ, hΓ_sub⟩
  · rintro ⟨Γ, hΓ, hΓ_sub⟩
    
    exact ⟨Γ, (completeness (Γ : Set (sentence L)) f).mpr hΓ, hΓ_sub⟩

end Fol
