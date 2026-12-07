import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Analysis.Real.Cardinality
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Sentence
import Conjectures.Erdos.P501V2.Flypitch4.RandomAlgebra
import Conjectures.Erdos.P501V2.Flypitch4.ForcingCH

open Fol bSet collapse_algebra Flypitch
open scoped Cardinal

namespace Flypitch.Erdos501





abbrev Pos (𝔹 : Type) [BooleanAlgebra 𝔹] : Type := {b : 𝔹 // ⊥ < b}

instance Pos.instNonempty (𝔹 : Type) [NontrivialCompleteBooleanAlgebra 𝔹] : Nonempty (Pos 𝔹) :=
  ⟨⟨⊤, nontrivial_bot_lt_top⟩⟩




abbrev BooleanCompletion (P : Type) [Preorder P] : Type :=
  Flypitch.RegularOpens (Topology.WithLowerSet P)

noncomputable instance BooleanCompletion.instNontrivialCBA (P : Type) [Preorder P] [Nonempty P] :
    NontrivialCompleteBooleanAlgebra (BooleanCompletion P) :=
  Flypitch.RegularOpens.instNontrivialCBA





abbrev RandomIndex : Type := (PSet.card_ex (Order.succ Cardinal.continuum)).Type

lemma mk_RandomIndex : #RandomIndex = Order.succ Cardinal.continuum :=
  @PSet.mk_type_mk_eq'' _ (Cardinal.aleph0_le_continuum.trans (Order.le_succ _))



abbrev 𝔹_random_succ_continuum : Type := randomAlgebra RandomIndex





noncomputable def 𝔹_col_random : Type :=
  BooleanCompletion (Pos 𝔹_collapse × Pos 𝔹_random_succ_continuum)

noncomputable instance 𝔹_col_random.instNontrivialCBA :
    NontrivialCompleteBooleanAlgebra 𝔹_col_random :=
  BooleanCompletion.instNontrivialCBA _

end Flypitch.Erdos501
