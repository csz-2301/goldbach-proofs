import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M33Stage2B04C02

noncomputable section

namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
set_option maxHeartbeats 0 in
def b1_k2_pack : { o : S2B1H2DOut // o = gatedVal True.intro (computeBand1_k2Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

end ExecMat
end T784G4.Stage2

end
