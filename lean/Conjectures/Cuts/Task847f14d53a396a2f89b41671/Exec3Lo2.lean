import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Patch

noncomputable section
namespace M847f.Exec3
open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2

set_option maxHeartbeats 0 in
def ok_lo16_box : PLift (walkStepCheckLo true false 15562394 920 cpLo_16 cpLo_17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo17_box : PLift (walkStepCheckLo true false 16474858 920 cpLo_17 cpLo_18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo18_box : PLift (walkStepCheckLo true false 17385692 920 cpLo_18 cpLo_19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo19_box : PLift (walkStepCheckLo true false 18295492 920 cpLo_19 cpLo_20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo20_box : PLift (walkStepCheckLo true false 19204642 920 cpLo_20 cpLo_21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo21_box : PLift (walkStepCheckLo true false 20109235 920 cpLo_21 cpLo_22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo22a_box : PLift (walkStepCheckLo true false 20151751 100 cpLo_22 cpLo_22a = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo22b_box : PLift (walkStepCheckLo true false 21006796 920 cpLo_22b cpLo_23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo23_box : PLift (walkStepCheckLo true false 21905902 920 cpLo_23 cpLo_24 = true) := ⟨by decide +kernel⟩

end M847f.Exec3
end
