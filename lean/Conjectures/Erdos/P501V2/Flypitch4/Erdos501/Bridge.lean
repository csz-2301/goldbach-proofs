import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.RealsInZFSet
import Conjectures.Erdos.P501V2.Flypitch4.Erdos501.ZFSetCOF

open Fol

namespace Flypitch.Erdos501



theorem stdStructure_realize_Erdos501_f_iff :
    Fol.realize_sentence stdStructure Erdos501_f ↔ erdos501_deepmind := by
  rw [realize_Erdos501_f_std]
  exact ⟨RealsInZFSet.erdos501_deepmind_of_std, ZFSetCOF.erdos501_std_of_deepmind⟩

end Flypitch.Erdos501
