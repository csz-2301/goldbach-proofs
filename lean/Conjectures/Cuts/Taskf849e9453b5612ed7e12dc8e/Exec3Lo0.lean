import Conjectures.Cuts.Taskf849e9453b5612ed7e12dc8e.Exec3Head

-- Adapted from Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc (commit 9c24ce3d2) by @hansontang.
noncomputable section
namespace Mac47.Exec3
open Mac47.Const Mac47.Pipeline Mac47.PipelineWalk Mac47.Exec1 Mac47.Exec2

set_option maxHeartbeats 0 in
noncomputable def ok_lo00_box : PLift (walkStepCheckLo false false 878501 880 cpLo_0 cpLo_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo01_box : PLift (walkStepCheckLo true false 1798105 920 cpLo_1 cpLo_2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo02_box : PLift (walkStepCheckLo true false 2718767 920 cpLo_2 cpLo_3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo03_box : PLift (walkStepCheckLo true false 3638480 920 cpLo_3 cpLo_4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo04_box : PLift (walkStepCheckLo true false 4558730 920 cpLo_4 cpLo_5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
noncomputable def ok_lo05_box : PLift (walkStepCheckLo true false 5478155 920 cpLo_5 cpLo_6 = true) := ⟨by decide +kernel⟩

end Mac47.Exec3
end
