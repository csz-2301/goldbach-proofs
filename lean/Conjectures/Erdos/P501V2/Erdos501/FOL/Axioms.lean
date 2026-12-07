import Conjectures.Erdos.P501V2.Erdos501.FOL.Collection

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol

namespace Erdos501.FOL



theorem tr_axiomOfEmptyset : tr axiomOfEmptyset = axiom_of_emptyset := rfl
theorem tr_axiomOfOrderedPairs : tr axiomOfOrderedPairs = axiom_of_ordered_pairs := rfl
theorem tr_axiomOfExtensionality : tr axiomOfExtensionality = axiom_of_extensionality := rfl
theorem tr_axiomOfUnion : tr axiomOfUnion = axiom_of_union := rfl
theorem tr_axiomOfPowerset : tr axiomOfPowerset = axiom_of_powerset := rfl
theorem tr_axiomOfInfinity : tr axiomOfInfinity = axiom_of_infinity := rfl
theorem tr_axiomOfRegularity : tr axiomOfRegularity = axiom_of_regularity := rfl
theorem tr_zornsLemma : tr zornsLemma = zorns_lemma := rfl



lemma axiom_of_emptyset_mem_ZFC : axiom_of_emptyset ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_ordered_pairs_mem_ZFC : axiom_of_ordered_pairs ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_extensionality_mem_ZFC : axiom_of_extensionality ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_union_mem_ZFC : axiom_of_union ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_powerset_mem_ZFC : axiom_of_powerset ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_infinity_mem_ZFC : axiom_of_infinity ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_regularity_mem_ZFC : axiom_of_regularity ∈ zfcRoot := by simp [zfcRoot]
lemma zorns_lemma_mem_ZFC : zorns_lemma ∈ zfcRoot := by simp [zfcRoot]
lemma axiom_of_collection_mem_ZFC {n : ℕ} (ϕ : bounded_formula L_ZFC (n + 2)) :
    axiom_of_collection ϕ ∈ zfcRoot := by
  simp only [zfcRoot, Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  exact Or.inr ⟨n, ϕ, rfl⟩



section

variable (S : Fol.Structure L_ZFC)

local instance instToMAxioms : L.Structure S.carrier := toM S



theorem toM_models_ZFC [Nonempty S.carrier] (h : Fol.all_realize_sentence S zfcRoot) : S.carrier ⊨ ZFC := by
  refine ⟨fun φ hφ => ?_⟩
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_range] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, ψ, rfl⟩
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfEmptyset ▸ h axiom_of_emptyset_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr
      (tr_axiomOfOrderedPairs ▸ h axiom_of_ordered_pairs_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr
      (tr_axiomOfExtensionality ▸ h axiom_of_extensionality_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfUnion ▸ h axiom_of_union_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfPowerset ▸ h axiom_of_powerset_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfInfinity ▸ h axiom_of_infinity_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_axiomOfRegularity ▸ h axiom_of_regularity_mem_ZFC)
  · exact (realize_sentence_tr S _).mpr (tr_zornsLemma ▸ h zorns_lemma_mem_ZFC)
  · exact toM_realize_collectionAxiom S ψ (h (axiom_of_collection_mem_ZFC (tr ψ)))

end

end Erdos501.FOL
