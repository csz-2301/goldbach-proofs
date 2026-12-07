import Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e.Exec3Patch

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc (commit 9c24ce3d2) by @hansontang.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
noncomputable def ok_lo18_box : PLift (walkStepCheckLo true false 17385692 920 cpLo_18 cpLo_19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo19_box : PLift (walkStepCheckLo true false 18295492 920 cpLo_19 cpLo_20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo20_box : PLift (walkStepCheckLo true false 19204642 920 cpLo_20 cpLo_21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo21_box : PLift (walkStepCheckLo true false 20109235 920 cpLo_21 cpLo_22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo22a_box : PLift (walkStepCheckLo true false 20151751 100 cpLo_22 cpLo_22a = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo22b_box : PLift (walkStepCheckLo true false 21006796 920 cpLo_22b cpLo_23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo23_box : PLift (walkStepCheckLo true false 21905902 920 cpLo_23 cpLo_24 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end
