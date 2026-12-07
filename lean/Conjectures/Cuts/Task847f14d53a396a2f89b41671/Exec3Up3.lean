import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Head

noncomputable section
namespace M847f.Exec3
open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2

set_option maxHeartbeats 0 in
def ok_up24_box : PLift (walkStepCheckUp true false 22799548 920 cpUp_24 cpUp_25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up25_box : PLift (walkStepCheckUp true false 23687622 920 cpUp_25 cpUp_26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up26_box : PLift (walkStepCheckUp true false 23898022 238 cpUp_26 cpUp_27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up27_box : PLift (walkStepCheckUp true true 24875977 1020 cpUp_27 cpUp_28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up28_box : PLift (walkStepCheckUp true true 25851123 1020 cpUp_28 cpUp_29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up29_box : PLift (walkStepCheckUp true true 26811700 1020 cpUp_29 cpUp_30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up30_box : PLift (walkStepCheckUp true true 27766576 1020 cpUp_30 cpUp_31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up31_box : PLift (walkStepCheckUp true true 28141466 414 cpUp_31 cpUp_32 = true) := ⟨by decide +kernel⟩

end M847f.Exec3
end
