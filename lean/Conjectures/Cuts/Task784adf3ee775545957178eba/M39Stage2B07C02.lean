import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M36Stage2B06C01

noncomputable section

namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def c2h1_0_bar : PLift (c2h1_0_pack.val = c2h1_48_0 ∧ Nat.beq (Nat.land c2h1_0_pack.val 0) 0 = true) :=
  ⟨⟨c2h1_0_pack_eq, c2h1_0_sync.down⟩⟩

def c2h1_1_bar : PLift (c2h1_1_pack.val = c2h1_48_1 ∧ Nat.beq (Nat.land c2h1_1_pack.val 0) 0 = true) :=
  ⟨⟨c2h1_1_pack_eq, c2h1_1_sync.down⟩⟩

def c2h1_2_bar : PLift (c2h1_2_pack.val = c2h1_48_2 ∧ Nat.beq (Nat.land c2h1_2_pack.val 0) 0 = true) :=
  ⟨⟨c2h1_2_pack_eq, c2h1_2_sync.down⟩⟩

end ExecMat
end T784G4.Stage2

end
