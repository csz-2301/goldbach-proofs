import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Head

noncomputable section
namespace M847f.Exec3
open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2

set_option maxHeartbeats 0 in
def ok_lo24_box : PLift (walkStepCheckLo true false 22799549 920 cpLo_24 cpLo_25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo25_box : PLift (walkStepCheckLo true false 23687623 920 cpLo_25 cpLo_26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo26_box : PLift (walkStepCheckLo true false 23898007 238 cpLo_26 cpLo_27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo27_box : PLift (walkStepCheckLo true true 24875978 1020 cpLo_27 cpLo_28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo28_box : PLift (walkStepCheckLo true true 25851124 1020 cpLo_28 cpLo_29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo29_box : PLift (walkStepCheckLo true true 26811701 1020 cpLo_29 cpLo_30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo30_box : PLift (walkStepCheckLo true true 27766577 1020 cpLo_30 cpLo_31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ok_lo31_box : PLift (walkStepCheckLo true true 28141466 414 cpLo_31 cpLo_32 = true) := ⟨by decide +kernel⟩

end M847f.Exec3
end
