import Conjectures.Erdos.P501V2.Erdos501.FOL.Sentence
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Main
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Hechler
import Conjectures.Erdos.P501V2.Flypitch4.Completeness

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol

namespace Erdos501.FOL



lemma exists_model_of_not_sprovable {φ : sentence L_ZFC} (h : ¬ (Fol.SentTheory.sprovable zfcRoot φ)) :
    ∃ S : Fol.Structure L_ZFC, Nonempty S.carrier ∧ (Fol.all_realize_sentence S zfcRoot) ∧ ¬ (Fol.realize_sentence S φ) := by
  rw [Fol.completeness] at h
  by_contra hcon
  apply h
  intro S hne hZ
  by_contra hφ
  exact hcon ⟨S, hne, hZ, hφ⟩

section

variable (S : Fol.Structure L_ZFC)

local instance instToMIndependence : L.Structure S.carrier := toM S



theorem not_models_of_countermodel [Nonempty S.carrier] (hZ : Fol.all_realize_sentence S zfcRoot) {φ : L.Sentence}
    (hφ : ¬ (S.carrier ⊨ φ)) : ¬ (ZFC ⊨ᵇ φ) := by
  rw [Theory.models_iff_not_satisfiable]
  intro hsat
  apply hsat
  have : S.carrier ⊨ ZFC ∪ {φ.not} :=
    Theory.model_union_iff.mpr ⟨toM_models_ZFC S hZ, Theory.model_singleton_iff.mpr hφ⟩
  exact Theory.Model.isSatisfiable S.carrier

end



theorem erdos501_not_provable : ¬ (ZFC ⊨ᵇ Erdos501.FOL.Erdos501) := by
  obtain ⟨S, hne, hZ, hφ⟩ :=
    exists_model_of_not_sprovable Flypitch.Erdos501.Hechler.Erdos501_f_unprovable
  have := hne
  refine not_models_of_countermodel S hZ ?_
  rw [realize_sentence_tr, tr_Erdos501]
  exact hφ



theorem erdos501_not_refutable : ¬ (ZFC ⊨ᵇ ∼Erdos501.FOL.Erdos501) := by
  obtain ⟨S, hne, hZ, hφ⟩ :=
    exists_model_of_not_sprovable Flypitch.Erdos501.neg_Erdos501_f_unprovable
  have := hne
  refine not_models_of_countermodel S hZ ?_
  rw [Sentence.realize_not, not_not, realize_sentence_tr, tr_Erdos501]
  exact not_not.mp hφ


theorem erdos501_independent :
    ¬ (ZFC ⊨ᵇ Erdos501.FOL.Erdos501) ∧ ¬ (ZFC ⊨ᵇ ∼Erdos501.FOL.Erdos501) :=
  ⟨erdos501_not_provable, erdos501_not_refutable⟩

end Erdos501.FOL
