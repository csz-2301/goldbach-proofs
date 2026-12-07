import Conjectures.Erdos.P501V2.Flypitch4.Zfc
import Conjectures.Erdos.P501V2.Flypitch4.Completeness
import Conjectures.Erdos.P501V2.Flypitch4.PrintFormula

open Fol bSet















theorem godel_completeness_theorem {L : Language} (T : SentTheory L) (ψ : sentence L) :
    (Fol.SentTheory.sprovable T ψ) ↔ ssatisfied T ψ :=
  completeness T ψ



theorem boolean_valued_soundness_theorem {L : Language} {β : Type*}
    [CompleteBooleanAlgebra β] {T : SentTheory L} {A : sentence L}
    (H : Fol.SentTheory.sprovable T A) : Fol.forced β T A :=
  forced_of_bsatisfied (boolean_formula_soundness (β := β) (Classical.choice H))



theorem fundamental_theorem_of_forcing {β : Type 0} [NontrivialCompleteBooleanAlgebra β] :
    Fol.all_forced_in ⊤ (V β) ZFC :=
  bSet_models_ZFC (β := β)


theorem ZFC_is_consistent {β : Type 0} [NontrivialCompleteBooleanAlgebra β] :
    SentTheory.is_consistent ZFC :=
  consis_of_exists_bmodel (β := β) (S := V β) bSet_models_ZFC


theorem CH_unprovable : ¬ (Fol.SentTheory.sprovable ZFC CH_f) :=
  CH_f_unprovable


theorem neg_CH_unprovable : ¬ (Fol.SentTheory.sprovable ZFC (bd_not CH_f : sentence L_ZFC)) :=
  neg_CH_f_unprovable


def independent {L : Language} (T : SentTheory L) (f : sentence L) : Prop :=
  (¬ Fol.SentTheory.sprovable T f) ∧ (¬ Fol.SentTheory.sprovable T (bd_not f : sentence L))


theorem independence_of_CH : independent ZFC CH_f :=
  ⟨CH_unprovable, neg_CH_unprovable⟩
