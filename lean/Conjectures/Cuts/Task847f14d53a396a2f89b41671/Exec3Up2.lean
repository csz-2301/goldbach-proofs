import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Patch

noncomputable section
namespace M847f.Exec3
open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2

set_option maxHeartbeats 0 in
def ok_up16_box : PLift (walkStepCheckUp true false 15562393 920 cpUp_16 cpUp_17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up17_box : PLift (walkStepCheckUp true false 16474857 920 cpUp_17 cpUp_18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up18_box : PLift (walkStepCheckUp true false 17385691 920 cpUp_18 cpUp_19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up19_box : PLift (walkStepCheckUp true false 18295491 920 cpUp_19 cpUp_20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up20_box : PLift (walkStepCheckUp true false 19204641 920 cpUp_20 cpUp_21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up21_box : PLift (walkStepCheckUp true false 20109234 920 cpUp_21 cpUp_22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up22a_box : PLift (walkStepCheckUp true false 20151750 100 cpUp_22 cpUp_22a = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up22b_box : PLift (walkStepCheckUp true false 21006795 920 cpUp_22b cpUp_23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_up23_box : PLift (walkStepCheckUp true false 21905901 920 cpUp_23 cpUp_24 = true) := ⟨by decide +kernel⟩

end M847f.Exec3
end
