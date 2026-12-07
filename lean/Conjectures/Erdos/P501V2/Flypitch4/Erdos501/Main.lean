import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Transfer
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.ColRandom

open Fol Flypitch bSet
open scoped Flypitch Fol

namespace Flypitch.Erdos501

open RandomForcing







theorem erdos501_ex_forced {ι : Type} (hι : Order.succ Cardinal.continuum ≤ Cardinal.mk ι) :
    Fol.forced_in (⊤) (V (randomAlgebra ι)) (Erdos501_ex_f) :=
  forced_Erdos501_ex_f_of Rdot plusDot timesDot ltDot zeroDot oneDot
    (completeOrderedField_and_erdosProperty_Rdot hι)


theorem erdos501_ex_of_random : Fol.forced_in (⊤) (V 𝔹_random_succ_continuum) (Erdos501_ex_f) :=
  erdos501_ex_forced mk_RandomIndex.ge



theorem V_random_models_ZFC : Fol.all_forced_in (⊤) (V 𝔹_random_succ_continuum) (ZFC) :=
  bSet_models_ZFC

instance V_random_nonempty : Nonempty (V 𝔹_random_succ_continuum) := ⟨bSet.empty⟩



theorem neg_Erdos501_ex_f_unprovable : ¬ (Fol.SentTheory.sprovable (ZFC) ((bd_not Erdos501_ex_f : sentence L_ZFC))) := by
  apply unprovable_of_model_neg (V 𝔹_random_succ_continuum) bSet_models_ZFC nontrivial_bot_lt_top
  rw [forced_in_not]
  exact erdos501_ex_of_random






theorem erdos501_of_random : Fol.forced_in (⊤) (V 𝔹_random_succ_continuum) (Erdos501_f) :=
  erdos501_forced mk_RandomIndex.ge



theorem neg_Erdos501_f_unprovable : ¬ (Fol.SentTheory.sprovable (ZFC) ((bd_not Erdos501_f : sentence L_ZFC))) := by
  apply unprovable_of_model_neg (V 𝔹_random_succ_continuum) bSet_models_ZFC nontrivial_bot_lt_top
  rw [forced_in_not]
  exact erdos501_of_random

end Flypitch.Erdos501
