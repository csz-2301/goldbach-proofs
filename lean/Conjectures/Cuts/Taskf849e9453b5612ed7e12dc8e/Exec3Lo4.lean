import Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e.Exec3Head

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc (commit 9c24ce3d2) by @hansontang.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
noncomputable def ok_lo24_box : PLift (walkStepCheckLo true false 22799549 920 cpLo_24 cpLo_25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo25_box : PLift (walkStepCheckLo true false 23687623 920 cpLo_25 cpLo_26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo26_box : PLift (walkStepCheckLo true false 23898007 238 cpLo_26 cpLo_27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo27_box : PLift (walkStepCheckLo true true 24875978 1020 cpLo_27 cpLo_28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo28_box : PLift (walkStepCheckLo true true 25851124 1020 cpLo_28 cpLo_29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo29_box : PLift (walkStepCheckLo true true 26709696 917 cpLo_29 cpLo_30 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end
