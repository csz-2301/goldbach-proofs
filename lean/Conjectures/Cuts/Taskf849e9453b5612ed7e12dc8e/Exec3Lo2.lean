import Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e.Exec3Head

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc (commit 9c24ce3d2) by @hansontang.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
noncomputable def ok_lo12_box : PLift (walkStepCheckLo true false 11904601 920 cpLo_12 cpLo_13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo13_box : PLift (walkStepCheckLo true false 12820151 920 cpLo_13 cpLo_14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo14_box : PLift (walkStepCheckLo true false 13734090 920 cpLo_14 cpLo_15 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo15_box : PLift (walkStepCheckLo true false 14648411 920 cpLo_15 cpLo_16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo16_box : PLift (walkStepCheckLo true false 15562394 920 cpLo_16 cpLo_17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo17_box : PLift (walkStepCheckLo true false 16474858 920 cpLo_17 cpLo_18 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end
