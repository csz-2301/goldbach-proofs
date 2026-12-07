import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Up0
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Up1
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Up2
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Up3
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Lo0
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Lo1
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Lo2
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Lo3

noncomputable section
namespace M847f.Exec3
open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2

theorem all_grid_up : ∀ r, 1 ≤ r → r < nGrid →
    Chebyshev.psi (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) ≤
      (M847f.MonotonicityBridge.node (jMin + 2 * r - 2) : ℝ) +
        (M847f.MonotonicityBridge.node (jMin + 2 * r - 2) : ℝ) /
          ((10080 : ℝ) * Real.log (M847f.MonotonicityBridge.node (jMin + 2 * r - 2) : ℝ)) := by
  have h0 : cpUp_0.Valid := by have hi := initCpUp_valid cachedPowerData_valid; rwa [cpUpEq_eq ok_cpUp_0] at hi
  have hu00 := walkStepCheckUp_sound (by decide) h0 (by decide) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) ok_up00_box.down
  have hu01 := walkStepCheckUp_sound (by decide) hu00.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up01_box.down
  have hu02 := walkStepCheckUp_sound (by decide) hu01.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up02_box.down
  have hu03 := walkStepCheckUp_sound (by decide) hu02.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up03_box.down
  have hu04 := walkStepCheckUp_sound (by decide) hu03.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up04_box.down
  have hu05 := walkStepCheckUp_sound (by decide) hu04.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up05_box.down
  have hu06 := walkStepCheckUp_sound (by decide) hu05.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up06_box.down
  have hu07 := walkStepCheckUp_sound (by decide) hu06.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up07_box.down
  have hu08 := walkStepCheckUp_sound (by decide) hu07.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up08_box.down
  have hu09 := walkStepCheckUp_sound (by decide) hu08.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up09_box.down
  have hu10 := walkStepCheckUp_sound (by decide) hu09.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up10_box.down
  have hu11 := walkStepCheckUp_sound (by decide) hu10.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up11_box.down
  have hu12 := walkStepCheckUp_sound (by decide) hu11.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up12_box.down
  have hu13 := walkStepCheckUp_sound (by decide) hu12.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up13_box.down
  have hu14 := walkStepCheckUp_sound (by decide) hu13.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up14_box.down
  have hu15 := walkStepCheckUp_sound (by decide) hu14.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up15_box.down
  have hu16 := walkStepCheckUp_sound (by decide) hu15.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up16_box.down
  have hu17 := walkStepCheckUp_sound (by decide) hu16.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up17_box.down
  have hu18 := walkStepCheckUp_sound (by decide) hu17.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up18_box.down
  have hu19 := walkStepCheckUp_sound (by decide) hu18.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up19_box.down
  have hu20 := walkStepCheckUp_sound (by decide) hu19.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up20_box.down
  have hu21 := walkStepCheckUp_sound (by decide) hu20.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up21_box.down
  have hu22a := walkStepCheckUp_sound (by decide) hu21.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up22a_box.down
  have hu22m := cpUp_22a_to_22b hu22a.1
  have hu22b := walkStepCheckUp_sound (by decide) hu22m.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up22b_box.down
  have hu22 : cpUp_23.Valid ∧ ∀ r, cpUp_22.r ≤ r → r < 21006795 → psiGridIneqUp r :=
    ⟨hu22b.1, fun r hr1 hr2 => by
      by_cases h1 : r < 20151750
      · exact hu22a.2 r hr1 h1
      · by_cases h2 : r = 20151750
        · subst h2; exact hu22m.2
        · exact hu22b.2 r (by dsimp [cpUp_22b]; omega) hr2⟩
  have hu23 := walkStepCheckUp_sound (by decide) hu22.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up23_box.down
  have hu24 := walkStepCheckUp_sound (by decide) hu23.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up24_box.down
  have hu25 := walkStepCheckUp_sound (by decide) hu24.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up25_box.down
  have hu26 := walkStepCheckUp_sound (by decide) hu25.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_up26_box.down
  have hu27 := walkStepCheckUp_sound (by decide) hu26.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_up27_box.down
  have hu28 := walkStepCheckUp_sound (by decide) hu27.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_up28_box.down
  have hu29 := walkStepCheckUp_sound (by decide) hu28.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_up29_box.down
  have hu30 := walkStepCheckUp_sound (by decide) hu29.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_up30_box.down
  have hu31 := walkStepCheckUp_sound (by decide) hu30.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_up31_box.down
  have hall : ∀ r, r < nGrid - 1 → psiGridIneqUp r := by
    intro r hrN
    by_cases h_00 : r < 878486
    · exact hu00.2 r (by dsimp [cpUp_0]; omega) h_00
    by_cases h_01 : r < 1798104
    · exact hu01.2 r (by dsimp [cpUp_1]; omega) h_01
    by_cases h_02 : r < 2718766
    · exact hu02.2 r (by dsimp [cpUp_2]; omega) h_02
    by_cases h_03 : r < 3638479
    · exact hu03.2 r (by dsimp [cpUp_3]; omega) h_03
    by_cases h_04 : r < 4558729
    · exact hu04.2 r (by dsimp [cpUp_4]; omega) h_04
    by_cases h_05 : r < 5478154
    · exact hu05.2 r (by dsimp [cpUp_5]; omega) h_05
    by_cases h_06 : r < 6397595
    · exact hu06.2 r (by dsimp [cpUp_6]; omega) h_06
    by_cases h_07 : r < 7316159
    · exact hu07.2 r (by dsimp [cpUp_7]; omega) h_07
    by_cases h_08 : r < 8234084
    · exact hu08.2 r (by dsimp [cpUp_8]; omega) h_08
    by_cases h_09 : r < 9151538
    · exact hu09.2 r (by dsimp [cpUp_9]; omega) h_09
    by_cases h_10 : r < 10069840
    · exact hu10.2 r (by dsimp [cpUp_10]; omega) h_10
    by_cases h_11 : r < 10987600
    · exact hu11.2 r (by dsimp [cpUp_11]; omega) h_11
    by_cases h_12 : r < 11904600
    · exact hu12.2 r (by dsimp [cpUp_12]; omega) h_12
    by_cases h_13 : r < 12820150
    · exact hu13.2 r (by dsimp [cpUp_13]; omega) h_13
    by_cases h_14 : r < 13734089
    · exact hu14.2 r (by dsimp [cpUp_14]; omega) h_14
    by_cases h_15 : r < 14648410
    · exact hu15.2 r (by dsimp [cpUp_15]; omega) h_15
    by_cases h_16 : r < 15562393
    · exact hu16.2 r (by dsimp [cpUp_16]; omega) h_16
    by_cases h_17 : r < 16474857
    · exact hu17.2 r (by dsimp [cpUp_17]; omega) h_17
    by_cases h_18 : r < 17385691
    · exact hu18.2 r (by dsimp [cpUp_18]; omega) h_18
    by_cases h_19 : r < 18295491
    · exact hu19.2 r (by dsimp [cpUp_19]; omega) h_19
    by_cases h_20 : r < 19204641
    · exact hu20.2 r (by dsimp [cpUp_20]; omega) h_20
    by_cases h_21 : r < 20109234
    · exact hu21.2 r (by dsimp [cpUp_21]; omega) h_21
    by_cases h_22 : r < 21006795
    · exact hu22.2 r (by dsimp [cpUp_22]; omega) h_22
    by_cases h_23 : r < 21905901
    · exact hu23.2 r (by dsimp [cpUp_23]; omega) h_23
    by_cases h_24 : r < 22799548
    · exact hu24.2 r (by dsimp [cpUp_24]; omega) h_24
    by_cases h_25 : r < 23687622
    · exact hu25.2 r (by dsimp [cpUp_25]; omega) h_25
    by_cases h_26 : r < 23898022
    · exact hu26.2 r (by dsimp [cpUp_26]; omega) h_26
    by_cases h_27 : r < 24875977
    · exact hu27.2 r (by dsimp [cpUp_27]; omega) h_27
    by_cases h_28 : r < 25851123
    · exact hu28.2 r (by dsimp [cpUp_28]; omega) h_28
    by_cases h_29 : r < 26811700
    · exact hu29.2 r (by dsimp [cpUp_29]; omega) h_29
    by_cases h_30 : r < 27766576
    · exact hu30.2 r (by dsimp [cpUp_30]; omega) h_30
    exact hu31.2 r (by dsimp [cpUp_31]; omega) (by dsimp [nGrid, jMin, jMax] at hrN; omega)
  intro r hr1 hrN
  have hcell := hall (r - 1) (by omega)
  unfold psiGridIneqUp at hcell
  have e1 : jMin + 2 * (r - 1) + 2 = jMin + 2 * r := by omega
  have e2 : jMin + 2 * (r - 1) = jMin + 2 * r - 2 := by omega
  rwa [e1, e2] at hcell

theorem all_grid_lo : ∀ r, r < nGrid - 1 →
    (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) -
      (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ) /
        ((10080 : ℝ) * Real.log (M847f.MonotonicityBridge.node (jMin + 2 * r + 2) : ℝ)) ≤
    Chebyshev.psi (M847f.MonotonicityBridge.node (jMin + 2 * r) : ℝ) := by
  have h0 : cpLo_0.Valid := by have hi := initCpLo_valid cachedPowerData_valid; rwa [cpLoEq_eq ok_cpLo_0] at hi
  have hl00 := walkStepCheckLo_sound (by decide) h0 (by decide) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) ok_lo00_box.down
  have hl01 := walkStepCheckLo_sound (by decide) hl00.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo01_box.down
  have hl02 := walkStepCheckLo_sound (by decide) hl01.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo02_box.down
  have hl03 := walkStepCheckLo_sound (by decide) hl02.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo03_box.down
  have hl04 := walkStepCheckLo_sound (by decide) hl03.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo04_box.down
  have hl05 := walkStepCheckLo_sound (by decide) hl04.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo05_box.down
  have hl06 := walkStepCheckLo_sound (by decide) hl05.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo06_box.down
  have hl07 := walkStepCheckLo_sound (by decide) hl06.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo07_box.down
  have hl08 := walkStepCheckLo_sound (by decide) hl07.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo08_box.down
  have hl09 := walkStepCheckLo_sound (by decide) hl08.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo09_box.down
  have hl10 := walkStepCheckLo_sound (by decide) hl09.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo10_box.down
  have hl11 := walkStepCheckLo_sound (by decide) hl10.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo11_box.down
  have hl12 := walkStepCheckLo_sound (by decide) hl11.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo12_box.down
  have hl13 := walkStepCheckLo_sound (by decide) hl12.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo13_box.down
  have hl14 := walkStepCheckLo_sound (by decide) hl13.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo14_box.down
  have hl15 := walkStepCheckLo_sound (by decide) hl14.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo15_box.down
  have hl16 := walkStepCheckLo_sound (by decide) hl15.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo16_box.down
  have hl17 := walkStepCheckLo_sound (by decide) hl16.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo17_box.down
  have hl18 := walkStepCheckLo_sound (by decide) hl17.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo18_box.down
  have hl19 := walkStepCheckLo_sound (by decide) hl18.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo19_box.down
  have hl20 := walkStepCheckLo_sound (by decide) hl19.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo20_box.down
  have hl21 := walkStepCheckLo_sound (by decide) hl20.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo21_box.down
  have hl22a := walkStepCheckLo_sound (by decide) hl21.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo22a_box.down
  have hl22m := cpLo_22a_to_22b hl22a.1
  have hl22b := walkStepCheckLo_sound (by decide) hl22m.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo22b_box.down
  have hl22 : cpLo_23.Valid ∧ ∀ r, cpLo_22.r ≤ r → r < 21006796 → psiGridIneqLo r :=
    ⟨hl22b.1, fun r hr1 hr2 => by
      by_cases h1 : r < 20151751
      · exact hl22a.2 r hr1 h1
      · by_cases h2 : r = 20151751
        · subst h2; exact hl22m.2
        · exact hl22b.2 r (by dsimp [cpLo_22b]; omega) hr2⟩
  have hl23 := walkStepCheckLo_sound (by decide) hl22.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo23_box.down
  have hl24 := walkStepCheckLo_sound (by decide) hl23.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo24_box.down
  have hl25 := walkStepCheckLo_sound (by decide) hl24.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo25_box.down
  have hl26 := walkStepCheckLo_sound (by decide) hl25.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) ok_lo26_box.down
  have hl27 := walkStepCheckLo_sound (by decide) hl26.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo27_box.down
  have hl28 := walkStepCheckLo_sound (by decide) hl27.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo28_box.down
  have hl29 := walkStepCheckLo_sound (by decide) hl28.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo29_box.down
  have hl30 := walkStepCheckLo_sound (by decide) hl29.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo30_box.down
  have hl31 := walkStepCheckLo_sound (by decide) hl30.1 (by decide) (fun h => by cases h) (fun _ => by decide) (fun h => by cases h) (fun _ => by decide) ok_lo31_box.down
  intro r hrN
  by_cases h_00 : r < 878501
  · exact hl00.2 r (by dsimp [cpLo_0]; omega) h_00
  by_cases h_01 : r < 1798105
  · exact hl01.2 r (by dsimp [cpLo_1]; omega) h_01
  by_cases h_02 : r < 2718767
  · exact hl02.2 r (by dsimp [cpLo_2]; omega) h_02
  by_cases h_03 : r < 3638480
  · exact hl03.2 r (by dsimp [cpLo_3]; omega) h_03
  by_cases h_04 : r < 4558730
  · exact hl04.2 r (by dsimp [cpLo_4]; omega) h_04
  by_cases h_05 : r < 5478155
  · exact hl05.2 r (by dsimp [cpLo_5]; omega) h_05
  by_cases h_06 : r < 6397596
  · exact hl06.2 r (by dsimp [cpLo_6]; omega) h_06
  by_cases h_07 : r < 7316160
  · exact hl07.2 r (by dsimp [cpLo_7]; omega) h_07
  by_cases h_08 : r < 8234085
  · exact hl08.2 r (by dsimp [cpLo_8]; omega) h_08
  by_cases h_09 : r < 9151539
  · exact hl09.2 r (by dsimp [cpLo_9]; omega) h_09
  by_cases h_10 : r < 10069841
  · exact hl10.2 r (by dsimp [cpLo_10]; omega) h_10
  by_cases h_11 : r < 10987601
  · exact hl11.2 r (by dsimp [cpLo_11]; omega) h_11
  by_cases h_12 : r < 11904601
  · exact hl12.2 r (by dsimp [cpLo_12]; omega) h_12
  by_cases h_13 : r < 12820151
  · exact hl13.2 r (by dsimp [cpLo_13]; omega) h_13
  by_cases h_14 : r < 13734090
  · exact hl14.2 r (by dsimp [cpLo_14]; omega) h_14
  by_cases h_15 : r < 14648411
  · exact hl15.2 r (by dsimp [cpLo_15]; omega) h_15
  by_cases h_16 : r < 15562394
  · exact hl16.2 r (by dsimp [cpLo_16]; omega) h_16
  by_cases h_17 : r < 16474858
  · exact hl17.2 r (by dsimp [cpLo_17]; omega) h_17
  by_cases h_18 : r < 17385692
  · exact hl18.2 r (by dsimp [cpLo_18]; omega) h_18
  by_cases h_19 : r < 18295492
  · exact hl19.2 r (by dsimp [cpLo_19]; omega) h_19
  by_cases h_20 : r < 19204642
  · exact hl20.2 r (by dsimp [cpLo_20]; omega) h_20
  by_cases h_21 : r < 20109235
  · exact hl21.2 r (by dsimp [cpLo_21]; omega) h_21
  by_cases h_22 : r < 21006796
  · exact hl22.2 r (by dsimp [cpLo_22]; omega) h_22
  by_cases h_23 : r < 21905902
  · exact hl23.2 r (by dsimp [cpLo_23]; omega) h_23
  by_cases h_24 : r < 22799549
  · exact hl24.2 r (by dsimp [cpLo_24]; omega) h_24
  by_cases h_25 : r < 23687623
  · exact hl25.2 r (by dsimp [cpLo_25]; omega) h_25
  by_cases h_26 : r < 23898007
  · exact hl26.2 r (by dsimp [cpLo_26]; omega) h_26
  by_cases h_27 : r < 24875978
  · exact hl27.2 r (by dsimp [cpLo_27]; omega) h_27
  by_cases h_28 : r < 25851124
  · exact hl28.2 r (by dsimp [cpLo_28]; omega) h_28
  by_cases h_29 : r < 26811701
  · exact hl29.2 r (by dsimp [cpLo_29]; omega) h_29
  by_cases h_30 : r < 27766577
  · exact hl30.2 r (by dsimp [cpLo_30]; omega) h_30
  exact hl31.2 r (by dsimp [cpLo_31]; omega) (by dsimp [nGrid, jMin, jMax] at hrN; omega)

-- ---------- Analytic Tail (n >= 1.28e14 via SchoenfeldRH) ----------

private theorem log_800000_le : Real.log (800000 : ℝ) ≤ 13.5924 := by
  rw [show (800000 : ℝ) = 2 ^ (8 : ℕ) * 5 ^ (5 : ℕ) by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem log_821241_le : Real.log (821241 : ℝ) ≤ 13.62 := by
  have h1 : (821241 : ℝ) = 800000 * (821241 / 800000) := by norm_num
  rw [h1, Real.log_mul (by positivity) (by positivity)]
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 821241 / 800000)
  linarith only [log_800000_le, h2]

private theorem log_140e12_le : Real.log (140000000000000 : ℝ) ≤ 32.578 := by
  have hle : (140000000000000 : ℝ) ≤ (2 : ℝ) ^ (47 : ℕ) := by norm_num
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  linarith only [h1, Real.log_two_lt_d9]

private theorem log_305e12_le : Real.log (305000000000000 : ℝ) ≤ 33.352 := by
  have hle : (305000000000000 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) * (5 : ℝ) ^ (19 : ℕ) := by norm_num
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  linarith only [h1, Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem zero_bound_up :
    (2580001 : ℝ) * SchoenfeldRH.zeroSumW (2580001 - 1 / 2) ≤ 29.99 := by
  let B0 : ℝ := 2580001 - 1 / 2
  have hB : 50 ≤ B0 := by norm_num [B0]
  have hlo : 1 ≤ B0 / Real.pi := by rw [one_le_div Real.pi_pos]; linarith only [hB, Real.pi_lt_d2]
  have hhi : B0 / Real.pi ≤ 821241 := by rw [div_le_iff₀ Real.pi_pos]; dsimp [B0]; linarith only [Real.pi_gt_d6]
  have hlog := (Real.log_le_log (by linarith only [hlo] : 0 < B0 / Real.pi) hhi).trans log_821241_le
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hlo) hlog 2
  have hdiv : Real.log (B0 / Real.pi) ^ 2 / (2 * Real.pi) ≤ 29.53 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsq, Real.pi_gt_d4]
  have hz := SchoenfeldRH.zeroSumW_le_of_RH' riemannHypothesis B0 hB
  have hn := SchoenfeldRH.zeroSumW_nonneg B0
  have hBpos : 0 < B0 := by linarith only [hB]
  have hzw : SchoenfeldRH.zeroSumW B0 ≤ 29.98 / B0 := by
    rw [le_div_iff₀ hBpos]; linarith only [hz, hdiv]
  have hmul := mul_le_mul_of_nonneg_left hzw (by norm_num : (0 : ℝ) ≤ 2580001)
  have hrat : (2580001 : ℝ) * (29.98 / B0) ≤ 29.99 := by norm_num [B0]
  exact hmul.trans hrat

private theorem zero_bound_lo :
    (2580001 : ℝ) * SchoenfeldRH.zeroSumW (2580001 + 1 / 2) ≤ 29.99 := by
  let B0 : ℝ := 2580001 + 1 / 2
  have hB : 50 ≤ B0 := by norm_num [B0]
  have hlo : 1 ≤ B0 / Real.pi := by rw [one_le_div Real.pi_pos]; linarith only [hB, Real.pi_lt_d2]
  have hhi : B0 / Real.pi ≤ 821241 := by rw [div_le_iff₀ Real.pi_pos]; dsimp [B0]; linarith only [Real.pi_gt_d6]
  have hlog := (Real.log_le_log (by linarith only [hlo] : 0 < B0 / Real.pi) hhi).trans log_821241_le
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hlo) hlog 2
  have hdiv : Real.log (B0 / Real.pi) ^ 2 / (2 * Real.pi) ≤ 29.53 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsq, Real.pi_gt_d4]
  have hz := SchoenfeldRH.zeroSumW_le_of_RH' riemannHypothesis B0 hB
  have hn := SchoenfeldRH.zeroSumW_nonneg B0
  change 2580001 * SchoenfeldRH.zeroSumW B0 ≤ 29.99
  dsimp only [B0] at *
  linarith only [hz, hn, hdiv]

private theorem odd_2580001 (k : ℕ) : (2580001 : ℝ) ≠ 2 * k := by
  intro h
  have h' : 2580001 = 2 * k := by exact_mod_cast h
  omega

private theorem tail_mid_bound {n : ℕ} (hn1 : 128000000000000 ≤ n) (hn2 : n ≤ 305000000000000) :
    |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) := by
  have hx : (128000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hup := SchoenfeldRH.psi_sub_le_of_RH riemannHypothesis n (by omega) 2580001 (by norm_num)
  have hlo := SchoenfeldRH.sub_psi_le_of_RH riemannHypothesis n (by omega) 2580001 (by norm_num) odd_2580001
  have hcu := mul_le_mul_of_nonneg_left zero_bound_up (Real.sqrt_nonneg (n : ℝ))
  have hcl := mul_le_mul_of_nonneg_left zero_bound_lo (by positivity : 0 ≤ Real.sqrt (n : ℝ) + 1)
  have habs : |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2580000 + 29.99 * Real.sqrt (n : ℝ) + 33 := by
    rw [abs_le]; constructor <;> linarith only [hup, hlo, hcu, hcl, hx]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  by_cases hsplit : n ≤ 140000000000000
  · have hxu : (n : ℝ) ≤ 140000000000000 := by exact_mod_cast hsplit
    have hlog_le : Real.log (n : ℝ) ≤ 32.578 :=
      (Real.log_le_log (by linarith) hxu).trans log_140e12_le
    have hrt : (11313708 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (n : ℝ))
    rw [← sq, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)] at hmul
    have hbud : (n : ℝ) / 2580000 + 29.99 * Real.sqrt (n : ℝ) + 33 ≤ (n : ℝ) / ((10080 : ℝ) * 32.578) := by
      have h1 : (n : ℝ) / ((10080 : ℝ) * 32.578) = (n : ℝ) * (100 / 32838624) := by ring
      have h2 : (29.99 : ℝ) * Real.sqrt (n : ℝ) = (2999 / 100 : ℝ) * Real.sqrt (n : ℝ) := by ring
      rw [h1, h2]; linarith only [hx, hrt, hmul]
    have hmono : (n : ℝ) / ((10080 : ℝ) * 32.578) ≤ (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    exact habs.trans (hbud.trans hmono)
  · have hxl : (140000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 140000000000000 ≤ n by omega)
    have hxu : (n : ℝ) ≤ 305000000000000 := by exact_mod_cast hn2
    have hlog_le : Real.log (n : ℝ) ≤ 33.352 :=
      (Real.log_le_log (by linarith) hxu).trans log_305e12_le
    have hrt : (11832159 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (n : ℝ))
    rw [← sq, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)] at hmul
    have hbud : (n : ℝ) / 2580000 + 29.99 * Real.sqrt (n : ℝ) + 33 ≤ (n : ℝ) / ((10080 : ℝ) * 33.352) := by
      have h1 : (n : ℝ) / ((10080 : ℝ) * 33.352) = (n : ℝ) * (100 / 33618816) := by ring
      have h2 : (29.99 : ℝ) * Real.sqrt (n : ℝ) = (2999 / 100 : ℝ) * Real.sqrt (n : ℝ) := by ring
      rw [h1, h2]; linarith only [hxl, hrt, hmul]
    have hmono : (n : ℝ) / ((10080 : ℝ) * 33.352) ≤ (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    exact habs.trans (hbud.trans hmono)

private theorem tail_high_bound {n : ℕ} (hn : 305000000000000 ≤ n) :
    |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) := by
  have hx : (305000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hsch := (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis (n : ℝ) (by linarith)).le
  let c0 : ℝ := 305000000000000
  have hc0 : 0 < c0 := by norm_num [c0]
  have hq : 1 ≤ (n : ℝ) / c0 := (one_le_div hc0).mpr hx
  let s : ℝ := ((n : ℝ) / c0) ^ (1 / 6 : ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow hq (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs6 : s ^ 6 = (n : ℝ) / c0 := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hlog_n : Real.log (n : ℝ) = Real.log c0 + 6 * Real.log s := by
    have h1 : (n : ℝ) = c0 * s ^ 6 := by rw [hs6]; field_simp [hc0.ne']
    rw [h1, Real.log_mul hc0.ne' (pow_ne_zero 6 hs0.ne'), Real.log_pow]
    norm_num
  have hlog_s : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hlog_le : Real.log (n : ℝ) ≤ 33.352 * s := by
    have hc0_log : Real.log c0 ≤ 33.352 := log_305e12_le
    linarith only [hlog_n, hlog_s, hc0_log, hs1]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog3 : Real.log (n : ℝ) ^ 3 ≤ 33.352 ^ 3 * s ^ 3 := by
    have h1 := pow_le_pow_left₀ hlog_pos.le hlog_le 3
    rw [mul_pow] at h1; exact h1
  have hrt_eq : Real.sqrt (n : ℝ) = Real.sqrt c0 * s ^ 3 := by
    have h1 : (n : ℝ) = c0 * (s ^ 3) ^ 2 := by rw [← pow_mul, hs6]; field_simp [hc0.ne']
    rw [h1, Real.sqrt_mul hc0.le, Real.sqrt_sq (by positivity)]
  have hrt_c0 : (17464249 : ℝ) ≤ Real.sqrt c0 := Real.le_sqrt_of_sq_le (by norm_num [c0])
  have hkey : (10080 : ℝ) * Real.log (n : ℝ) ^ 3 ≤ 8 * Real.pi * Real.sqrt (n : ℝ) := by
    have hs3_pos : 0 ≤ s ^ 3 := by positivity
    have h1 : (10080 : ℝ) * Real.log (n : ℝ) ^ 3 ≤ (10080 * 33.352 ^ 3) * s ^ 3 := by nlinarith
    have h2 : (10080 * 33.352 ^ 3 : ℝ) ≤ 8 * Real.pi * 17464249 := by linarith only [Real.pi_gt_d4]
    have h3 : (8 * Real.pi * 17464249) * s ^ 3 ≤ 8 * Real.pi * (Real.sqrt c0 * s ^ 3) := by
      have hpi : 0 ≤ 8 * Real.pi := by positivity
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrt_c0 hs3_pos) hpi
      linarith only [hm]
    rw [hrt_eq]; linarith only [h1, h2, h3, hs3_pos, mul_le_mul_of_nonneg_right h2 hs3_pos]
  have hgoal : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 2 / (8 * Real.pi) ≤
      (n : ℝ) / ((10080 : ℝ) * Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hx0.le
    have hm := mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg (n : ℝ))
    have hlhs : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 2 * ((10080 : ℝ) * Real.log (n : ℝ)) =
        Real.sqrt (n : ℝ) * ((10080 : ℝ) * Real.log (n : ℝ) ^ 3) := by ring
    have hrhs : (n : ℝ) * (8 * Real.pi) = Real.sqrt (n : ℝ) * (8 * Real.pi * Real.sqrt (n : ℝ)) := by
      calc (n : ℝ) * (8 * Real.pi) = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (8 * Real.pi) := by rw [hsq]
        _ = Real.sqrt (n : ℝ) * (8 * Real.pi * Real.sqrt (n : ℝ)) := by ring
    rw [hlhs, hrhs]; exact hm
  exact hsch.trans hgoal

private theorem sum_range_vonMangoldt_eq_psi (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k = Chebyshev.psi (n : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

theorem main_psi_bound :
    ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
      |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - (x1 : ℝ)| ≤
        (x1 : ℝ) / ((10080 : ℝ) * Real.log (x1 : ℝ)) := by
  intro x1 hx1
  rw [sum_range_vonMangoldt_eq_psi]
  by_cases hfin : x1 ≤ 128000000000000
  · have hup := M847f.MonotonicityBridge.psi_upper_of_grid hnode_min hnode_max all_grid_up x1 hx1 hfin
    have hlo := M847f.MonotonicityBridge.psi_lower_of_grid hnode_min hnode_max all_grid_lo x1 hx1 hfin
    rw [abs_le]; constructor <;> linarith
  · by_cases hmid : x1 ≤ 305000000000000
    · exact tail_mid_bound (by omega) hmid
    · exact tail_high_bound (by omega)

end M847f.Exec3
end

theorem Conjectures.Cuts.Task847f14d53a396a2f89b41671 :
    ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
      |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ↑x1| ≤
        ↑x1 / ((10080 : ℝ) * Real.log ↑x1) :=
  M847f.Exec3.main_psi_bound
