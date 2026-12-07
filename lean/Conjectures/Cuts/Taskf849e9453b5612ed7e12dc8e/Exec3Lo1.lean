import Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e.Exec3Head

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc (commit 9c24ce3d2) by @hansontang.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
noncomputable def ok_lo06_box : PLift (walkStepCheckLo true false 6397596 920 cpLo_6 cpLo_7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo07_box : PLift (walkStepCheckLo true false 7316160 920 cpLo_7 cpLo_8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo08_box : PLift (walkStepCheckLo true false 8234085 920 cpLo_8 cpLo_9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo09_box : PLift (walkStepCheckLo true false 9151539 920 cpLo_9 cpLo_10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo10_box : PLift (walkStepCheckLo true false 10069841 920 cpLo_10 cpLo_11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo11_box : PLift (walkStepCheckLo true false 10987601 920 cpLo_11 cpLo_12 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end
