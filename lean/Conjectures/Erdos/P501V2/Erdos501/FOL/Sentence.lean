import Conjectures.Erdos.P501V2.Erdos501.FOL.Axioms
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Sentence
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.Bridge

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open Fol

namespace Erdos501.FOL

set_option maxRecDepth 100000 in

theorem tr_Erdos501 : tr Erdos501.FOL.Erdos501 = Flypitch.Erdos501.Erdos501_f := rfl



theorem zfsetStructure_eq_toM : zfsetStructure = toM Flypitch.Erdos501.stdStructure := by
  refine Structure.ext ?_ ?_
  · funext n f xs
    cases f <;> rfl
  · funext n r xs
    cases r
    rfl




theorem realize_Erdos501_iff :
    (ZFSet.{0} ⊨ Erdos501.FOL.Erdos501) ↔ Flypitch.Erdos501.erdos501_deepmind := by
  rw [zfsetStructure_eq_toM]
  have h := realize_sentence_tr Flypitch.Erdos501.stdStructure Erdos501.FOL.Erdos501
  rw [tr_Erdos501] at h
  exact h.trans Flypitch.Erdos501.stdStructure_realize_Erdos501_f_iff

end Erdos501.FOL
