import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M17Stage1P04

noncomputable section

namespace T784G4.Stage1
open Finset T784G4.Spec T784G4.Stage1.SwarSound T784G4.Stage1.BaseSieve128
open T784G4.Const (M R B r0 off nRows lenB L1 W1 qSplit wheel nAnchors Q Q56 eps1)
def bar_005 : PLift (RBlkOk 320 8 s40.val ∧ RBlkOk 328 8 s41.val ∧ RBlkOk 336 8 s42.val ∧ RBlkOk 344 8 s43.val ∧ RBlkOk 352 8 s44.val ∧ RBlkOk 360 8 s45.val ∧ RBlkOk 368 8 s46.val ∧ RBlkOk 376 8 s47.val) := ⟨⟨k40, k41, k42, k43, k44, k45, k46, k47⟩⟩
def s48 : { r : SegRes // r = rng 4 384 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k48 : RBlkOk 384 8 s48.val := bv s48
def s49 : { r : SegRes // r = rng 4 392 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k49 : RBlkOk 392 8 s49.val := bv s49
def s50 : { r : SegRes // r = rng 4 400 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k50 : RBlkOk 400 8 s50.val := bv s50
def s51 : { r : SegRes // r = rng 4 408 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k51 : RBlkOk 408 8 s51.val := bv s51
def s52 : { r : SegRes // r = rng 4 416 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k52 : RBlkOk 416 8 s52.val := bv s52
def s53 : { r : SegRes // r = rng 4 424 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k53 : RBlkOk 424 8 s53.val := bv s53
def s54 : { r : SegRes // r = rng 4 432 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k54 : RBlkOk 432 8 s54.val := bv s54
def s55 : { r : SegRes // r = rng 4 440 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k55 : RBlkOk 440 8 s55.val := bv s55
def bar_006 : PLift (RBlkOk 384 8 s48.val ∧ RBlkOk 392 8 s49.val ∧ RBlkOk 400 8 s50.val ∧ RBlkOk 408 8 s51.val ∧ RBlkOk 416 8 s52.val ∧ RBlkOk 424 8 s53.val ∧ RBlkOk 432 8 s54.val ∧ RBlkOk 440 8 s55.val) := ⟨⟨k48, k49, k50, k51, k52, k53, k54, k55⟩⟩
def s56 : { r : SegRes // r = rng 4 448 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k56 : RBlkOk 448 8 s56.val := bv s56
def s57 : { r : SegRes // r = rng 4 456 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k57 : RBlkOk 456 8 s57.val := bv s57
def s58 : { r : SegRes // r = rng 4 464 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k58 : RBlkOk 464 8 s58.val := bv s58
def s59 : { r : SegRes // r = rng 4 472 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k59 : RBlkOk 472 8 s59.val := bv s59
def s60 : { r : SegRes // r = rng 4 480 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k60 : RBlkOk 480 8 s60.val := bv s60
def s61 : { r : SegRes // r = rng 4 488 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k61 : RBlkOk 488 8 s61.val := bv s61
def s62 : { r : SegRes // r = rng 4 496 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k62 : RBlkOk 496 8 s62.val := bv s62
def s63 : { r : SegRes // r = rng 4 504 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k63 : RBlkOk 504 8 s63.val := bv s63
def bar_007 : PLift (RBlkOk 448 8 s56.val ∧ RBlkOk 456 8 s57.val ∧ RBlkOk 464 8 s58.val ∧ RBlkOk 472 8 s59.val ∧ RBlkOk 480 8 s60.val ∧ RBlkOk 488 8 s61.val ∧ RBlkOk 496 8 s62.val ∧ RBlkOk 504 8 s63.val) := ⟨⟨k56, k57, k58, k59, k60, k61, k62, k63⟩⟩
def s64 : { r : SegRes // r = rng 4 512 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k64 : RBlkOk 512 8 s64.val := bv s64
def s65 : { r : SegRes // r = rng 4 520 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k65 : RBlkOk 520 8 s65.val := bv s65
def s66 : { r : SegRes // r = rng 4 528 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k66 : RBlkOk 528 8 s66.val := bv s66
def s67 : { r : SegRes // r = rng 4 536 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k67 : RBlkOk 536 8 s67.val := bv s67
def s68 : { r : SegRes // r = rng 4 544 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k68 : RBlkOk 544 8 s68.val := bv s68
def s69 : { r : SegRes // r = rng 4 552 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k69 : RBlkOk 552 8 s69.val := bv s69
def s70 : { r : SegRes // r = rng 4 560 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k70 : RBlkOk 560 8 s70.val := bv s70
def s71 : { r : SegRes // r = rng 4 568 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k71 : RBlkOk 568 8 s71.val := bv s71
def bar_008 : PLift (RBlkOk 512 8 s64.val ∧ RBlkOk 520 8 s65.val ∧ RBlkOk 528 8 s66.val ∧ RBlkOk 536 8 s67.val ∧ RBlkOk 544 8 s68.val ∧ RBlkOk 552 8 s69.val ∧ RBlkOk 560 8 s70.val ∧ RBlkOk 568 8 s71.val) := ⟨⟨k64, k65, k66, k67, k68, k69, k70, k71⟩⟩
def s72 : { r : SegRes // r = rng 4 576 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k72 : RBlkOk 576 8 s72.val := bv s72
def s73 : { r : SegRes // r = rng 4 584 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k73 : RBlkOk 584 8 s73.val := bv s73
def s74 : { r : SegRes // r = rng 4 592 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k74 : RBlkOk 592 8 s74.val := bv s74
def s75 : { r : SegRes // r = rng 4 600 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k75 : RBlkOk 600 8 s75.val := bv s75
def s76 : { r : SegRes // r = rng 4 608 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k76 : RBlkOk 608 8 s76.val := bv s76
def s77 : { r : SegRes // r = rng 4 616 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k77 : RBlkOk 616 8 s77.val := bv s77
def s78 : { r : SegRes // r = rng 4 624 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k78 : RBlkOk 624 8 s78.val := bv s78
def s79 : { r : SegRes // r = rng 4 632 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k79 : RBlkOk 632 8 s79.val := bv s79
def bar_009 : PLift (RBlkOk 576 8 s72.val ∧ RBlkOk 584 8 s73.val ∧ RBlkOk 592 8 s74.val ∧ RBlkOk 600 8 s75.val ∧ RBlkOk 608 8 s76.val ∧ RBlkOk 616 8 s77.val ∧ RBlkOk 624 8 s78.val ∧ RBlkOk 632 8 s79.val) := ⟨⟨k72, k73, k74, k75, k76, k77, k78, k79⟩⟩
def s80 : { r : SegRes // r = rng 4 640 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k80 : RBlkOk 640 8 s80.val := bv s80
def s81 : { r : SegRes // r = rng 4 648 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k81 : RBlkOk 648 8 s81.val := bv s81
def s82 : { r : SegRes // r = rng 4 656 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k82 : RBlkOk 656 8 s82.val := bv s82
def s83 : { r : SegRes // r = rng 4 664 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k83 : RBlkOk 664 8 s83.val := bv s83
def s84 : { r : SegRes // r = rng 4 672 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k84 : RBlkOk 672 8 s84.val := bv s84
def s85 : { r : SegRes // r = rng 4 680 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k85 : RBlkOk 680 8 s85.val := bv s85
def s86 : { r : SegRes // r = rng 4 688 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k86 : RBlkOk 688 8 s86.val := bv s86
def s87 : { r : SegRes // r = rng 4 696 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k87 : RBlkOk 696 8 s87.val := bv s87
def bar_010 : PLift (RBlkOk 640 8 s80.val ∧ RBlkOk 648 8 s81.val ∧ RBlkOk 656 8 s82.val ∧ RBlkOk 664 8 s83.val ∧ RBlkOk 672 8 s84.val ∧ RBlkOk 680 8 s85.val ∧ RBlkOk 688 8 s86.val ∧ RBlkOk 696 8 s87.val) := ⟨⟨k80, k81, k82, k83, k84, k85, k86, k87⟩⟩
def s88 : { r : SegRes // r = rng 4 704 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k88 : RBlkOk 704 8 s88.val := bv s88
def s89 : { r : SegRes // r = rng 4 712 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k89 : RBlkOk 712 8 s89.val := bv s89
def s90 : { r : SegRes // r = rng 4 720 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k90 : RBlkOk 720 8 s90.val := bv s90
def s91 : { r : SegRes // r = rng 4 728 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k91 : RBlkOk 728 8 s91.val := bv s91
def s92 : { r : SegRes // r = rng 4 736 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k92 : RBlkOk 736 8 s92.val := bv s92
def s93 : { r : SegRes // r = rng 4 744 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k93 : RBlkOk 744 8 s93.val := bv s93
def s94 : { r : SegRes // r = rng 4 752 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k94 : RBlkOk 752 8 s94.val := bv s94
def s95 : { r : SegRes // r = rng 4 760 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k95 : RBlkOk 760 8 s95.val := bv s95
def bar_011 : PLift (RBlkOk 704 8 s88.val ∧ RBlkOk 712 8 s89.val ∧ RBlkOk 720 8 s90.val ∧ RBlkOk 728 8 s91.val ∧ RBlkOk 736 8 s92.val ∧ RBlkOk 744 8 s93.val ∧ RBlkOk 752 8 s94.val ∧ RBlkOk 760 8 s95.val) := ⟨⟨k88, k89, k90, k91, k92, k93, k94, k95⟩⟩
def s96 : { r : SegRes // r = rng 4 768 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k96 : RBlkOk 768 8 s96.val := bv s96
def s97 : { r : SegRes // r = rng 4 776 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k97 : RBlkOk 776 8 s97.val := bv s97
def s98 : { r : SegRes // r = rng 4 784 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k98 : RBlkOk 784 8 s98.val := bv s98
def s99 : { r : SegRes // r = rng 4 792 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k99 : RBlkOk 792 8 s99.val := bv s99
def s100 : { r : SegRes // r = rng 4 800 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k100 : RBlkOk 800 8 s100.val := bv s100
def s101 : { r : SegRes // r = rng 4 808 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k101 : RBlkOk 808 8 s101.val := bv s101
def s102 : { r : SegRes // r = rng 4 816 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k102 : RBlkOk 816 8 s102.val := bv s102
def s103 : { r : SegRes // r = rng 4 824 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k103 : RBlkOk 824 8 s103.val := bv s103
def bar_012 : PLift (RBlkOk 768 8 s96.val ∧ RBlkOk 776 8 s97.val ∧ RBlkOk 784 8 s98.val ∧ RBlkOk 792 8 s99.val ∧ RBlkOk 800 8 s100.val ∧ RBlkOk 808 8 s101.val ∧ RBlkOk 816 8 s102.val ∧ RBlkOk 824 8 s103.val) := ⟨⟨k96, k97, k98, k99, k100, k101, k102, k103⟩⟩
def s104 : { r : SegRes // r = rng 4 832 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k104 : RBlkOk 832 8 s104.val := bv s104
def s105 : { r : SegRes // r = rng 4 840 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k105 : RBlkOk 840 8 s105.val := bv s105
def s106 : { r : SegRes // r = rng 4 848 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k106 : RBlkOk 848 8 s106.val := bv s106
def s107 : { r : SegRes // r = rng 4 856 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k107 : RBlkOk 856 8 s107.val := bv s107
def s108 : { r : SegRes // r = rng 4 864 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k108 : RBlkOk 864 8 s108.val := bv s108
def s109 : { r : SegRes // r = rng 4 872 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k109 : RBlkOk 872 8 s109.val := bv s109
def s110 : { r : SegRes // r = rng 4 880 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k110 : RBlkOk 880 8 s110.val := bv s110
def s111 : { r : SegRes // r = rng 4 888 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k111 : RBlkOk 888 8 s111.val := bv s111
def bar_013 : PLift (RBlkOk 832 8 s104.val ∧ RBlkOk 840 8 s105.val ∧ RBlkOk 848 8 s106.val ∧ RBlkOk 856 8 s107.val ∧ RBlkOk 864 8 s108.val ∧ RBlkOk 872 8 s109.val ∧ RBlkOk 880 8 s110.val ∧ RBlkOk 888 8 s111.val) := ⟨⟨k104, k105, k106, k107, k108, k109, k110, k111⟩⟩
def s112 : { r : SegRes // r = rng 4 896 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k112 : RBlkOk 896 8 s112.val := bv s112
def s113 : { r : SegRes // r = rng 4 904 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k113 : RBlkOk 904 8 s113.val := bv s113
def s114 : { r : SegRes // r = rng 4 912 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k114 : RBlkOk 912 8 s114.val := bv s114
def s115 : { r : SegRes // r = rng 4 920 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k115 : RBlkOk 920 8 s115.val := bv s115
def s116 : { r : SegRes // r = rng 4 928 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k116 : RBlkOk 928 8 s116.val := bv s116
def s117 : { r : SegRes // r = rng 4 936 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k117 : RBlkOk 936 8 s117.val := bv s117
def s118 : { r : SegRes // r = rng 4 944 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k118 : RBlkOk 944 8 s118.val := bv s118
def s119 : { r : SegRes // r = rng 4 952 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k119 : RBlkOk 952 8 s119.val := bv s119
def bar_014 : PLift (RBlkOk 896 8 s112.val ∧ RBlkOk 904 8 s113.val ∧ RBlkOk 912 8 s114.val ∧ RBlkOk 920 8 s115.val ∧ RBlkOk 928 8 s116.val ∧ RBlkOk 936 8 s117.val ∧ RBlkOk 944 8 s118.val ∧ RBlkOk 952 8 s119.val) := ⟨⟨k112, k113, k114, k115, k116, k117, k118, k119⟩⟩
def s120 : { r : SegRes // r = rng 4 960 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k120 : RBlkOk 960 8 s120.val := bv s120
def s121 : { r : SegRes // r = rng 4 968 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k121 : RBlkOk 968 8 s121.val := bv s121
def s122 : { r : SegRes // r = rng 4 976 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k122 : RBlkOk 976 8 s122.val := bv s122
def s123 : { r : SegRes // r = rng 4 984 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k123 : RBlkOk 984 8 s123.val := bv s123
def s124 : { r : SegRes // r = rng 4 992 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k124 : RBlkOk 992 8 s124.val := bv s124
def s125 : { r : SegRes // r = rng 4 1000 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k125 : RBlkOk 1000 8 s125.val := bv s125
def s126 : { r : SegRes // r = rng 4 1008 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k126 : RBlkOk 1008 8 s126.val := bv s126
def s127 : { r : SegRes // r = rng 4 1016 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k127 : RBlkOk 1016 8 s127.val := bv s127
def bar_015 : PLift (RBlkOk 960 8 s120.val ∧ RBlkOk 968 8 s121.val ∧ RBlkOk 976 8 s122.val ∧ RBlkOk 984 8 s123.val ∧ RBlkOk 992 8 s124.val ∧ RBlkOk 1000 8 s125.val ∧ RBlkOk 1008 8 s126.val ∧ RBlkOk 1016 8 s127.val) := ⟨⟨k120, k121, k122, k123, k124, k125, k126, k127⟩⟩
def s128 : { r : SegRes // r = rng 4 1024 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k128 : RBlkOk 1024 8 s128.val := bv s128
def s129 : { r : SegRes // r = rng 4 1032 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k129 : RBlkOk 1032 8 s129.val := bv s129
def s130 : { r : SegRes // r = rng 4 1040 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k130 : RBlkOk 1040 8 s130.val := bv s130
def s131 : { r : SegRes // r = rng 4 1048 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k131 : RBlkOk 1048 8 s131.val := bv s131
def s132 : { r : SegRes // r = rng 4 1056 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k132 : RBlkOk 1056 8 s132.val := bv s132
def s133 : { r : SegRes // r = rng 4 1064 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k133 : RBlkOk 1064 8 s133.val := bv s133
def s134 : { r : SegRes // r = rng 4 1072 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k134 : RBlkOk 1072 8 s134.val := bv s134
def s135 : { r : SegRes // r = rng 4 1080 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k135 : RBlkOk 1080 8 s135.val := bv s135
def bar_016 : PLift (RBlkOk 1024 8 s128.val ∧ RBlkOk 1032 8 s129.val ∧ RBlkOk 1040 8 s130.val ∧ RBlkOk 1048 8 s131.val ∧ RBlkOk 1056 8 s132.val ∧ RBlkOk 1064 8 s133.val ∧ RBlkOk 1072 8 s134.val ∧ RBlkOk 1080 8 s135.val) := ⟨⟨k128, k129, k130, k131, k132, k133, k134, k135⟩⟩
def s136 : { r : SegRes // r = rng 4 1088 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k136 : RBlkOk 1088 8 s136.val := bv s136
def s137 : { r : SegRes // r = rng 4 1096 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k137 : RBlkOk 1096 8 s137.val := bv s137
def s138 : { r : SegRes // r = rng 4 1104 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k138 : RBlkOk 1104 8 s138.val := bv s138
def s139 : { r : SegRes // r = rng 4 1112 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k139 : RBlkOk 1112 8 s139.val := bv s139
def s140 : { r : SegRes // r = rng 4 1120 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k140 : RBlkOk 1120 8 s140.val := bv s140
def s141 : { r : SegRes // r = rng 4 1128 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k141 : RBlkOk 1128 8 s141.val := bv s141
def s142 : { r : SegRes // r = rng 4 1136 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k142 : RBlkOk 1136 8 s142.val := bv s142
def s143 : { r : SegRes // r = rng 4 1144 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k143 : RBlkOk 1144 8 s143.val := bv s143
def bar_017 : PLift (RBlkOk 1088 8 s136.val ∧ RBlkOk 1096 8 s137.val ∧ RBlkOk 1104 8 s138.val ∧ RBlkOk 1112 8 s139.val ∧ RBlkOk 1120 8 s140.val ∧ RBlkOk 1128 8 s141.val ∧ RBlkOk 1136 8 s142.val ∧ RBlkOk 1144 8 s143.val) := ⟨⟨k136, k137, k138, k139, k140, k141, k142, k143⟩⟩
def s144 : { r : SegRes // r = rng 4 1152 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k144 : RBlkOk 1152 8 s144.val := bv s144
def s145 : { r : SegRes // r = rng 4 1160 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k145 : RBlkOk 1160 8 s145.val := bv s145
def s146 : { r : SegRes // r = rng 4 1168 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k146 : RBlkOk 1168 8 s146.val := bv s146
def s147 : { r : SegRes // r = rng 4 1176 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k147 : RBlkOk 1176 8 s147.val := bv s147
def s148 : { r : SegRes // r = rng 4 1184 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k148 : RBlkOk 1184 8 s148.val := bv s148
def s149 : { r : SegRes // r = rng 4 1192 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k149 : RBlkOk 1192 8 s149.val := bv s149
def s150 : { r : SegRes // r = rng 4 1200 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k150 : RBlkOk 1200 8 s150.val := bv s150
def s151 : { r : SegRes // r = rng 4 1208 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k151 : RBlkOk 1208 8 s151.val := bv s151
def bar_018 : PLift (RBlkOk 1152 8 s144.val ∧ RBlkOk 1160 8 s145.val ∧ RBlkOk 1168 8 s146.val ∧ RBlkOk 1176 8 s147.val ∧ RBlkOk 1184 8 s148.val ∧ RBlkOk 1192 8 s149.val ∧ RBlkOk 1200 8 s150.val ∧ RBlkOk 1208 8 s151.val) := ⟨⟨k144, k145, k146, k147, k148, k149, k150, k151⟩⟩
def s152 : { r : SegRes // r = rng 4 1216 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k152 : RBlkOk 1216 8 s152.val := bv s152
def s153 : { r : SegRes // r = rng 4 1224 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k153 : RBlkOk 1224 8 s153.val := bv s153
def s154 : { r : SegRes // r = rng 4 1232 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k154 : RBlkOk 1232 8 s154.val := bv s154
def s155 : { r : SegRes // r = rng 4 1240 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k155 : RBlkOk 1240 8 s155.val := bv s155
def s156 : { r : SegRes // r = rng 4 1248 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k156 : RBlkOk 1248 8 s156.val := bv s156
def s157 : { r : SegRes // r = rng 4 1256 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k157 : RBlkOk 1256 8 s157.val := bv s157
def s158 : { r : SegRes // r = rng 4 1264 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k158 : RBlkOk 1264 8 s158.val := bv s158
def s159 : { r : SegRes // r = rng 4 1272 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k159 : RBlkOk 1272 8 s159.val := bv s159
def bar_019 : PLift (RBlkOk 1216 8 s152.val ∧ RBlkOk 1224 8 s153.val ∧ RBlkOk 1232 8 s154.val ∧ RBlkOk 1240 8 s155.val ∧ RBlkOk 1248 8 s156.val ∧ RBlkOk 1256 8 s157.val ∧ RBlkOk 1264 8 s158.val ∧ RBlkOk 1272 8 s159.val) := ⟨⟨k152, k153, k154, k155, k156, k157, k158, k159⟩⟩
def s160 : { r : SegRes // r = rng 4 1280 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k160 : RBlkOk 1280 8 s160.val := bv s160
def s161 : { r : SegRes // r = rng 4 1288 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k161 : RBlkOk 1288 8 s161.val := bv s161
def s162 : { r : SegRes // r = rng 4 1296 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k162 : RBlkOk 1296 8 s162.val := bv s162
def s163 : { r : SegRes // r = rng 4 1304 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k163 : RBlkOk 1304 8 s163.val := bv s163
def s164 : { r : SegRes // r = rng 4 1312 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k164 : RBlkOk 1312 8 s164.val := bv s164
def s165 : { r : SegRes // r = rng 4 1320 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k165 : RBlkOk 1320 8 s165.val := bv s165
def s166 : { r : SegRes // r = rng 4 1328 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k166 : RBlkOk 1328 8 s166.val := bv s166
def s167 : { r : SegRes // r = rng 4 1336 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k167 : RBlkOk 1336 8 s167.val := bv s167
def bar_020 : PLift (RBlkOk 1280 8 s160.val ∧ RBlkOk 1288 8 s161.val ∧ RBlkOk 1296 8 s162.val ∧ RBlkOk 1304 8 s163.val ∧ RBlkOk 1312 8 s164.val ∧ RBlkOk 1320 8 s165.val ∧ RBlkOk 1328 8 s166.val ∧ RBlkOk 1336 8 s167.val) := ⟨⟨k160, k161, k162, k163, k164, k165, k166, k167⟩⟩
def s168 : { r : SegRes // r = rng 4 1344 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k168 : RBlkOk 1344 8 s168.val := bv s168
def s169 : { r : SegRes // r = rng 4 1352 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k169 : RBlkOk 1352 8 s169.val := bv s169
def s170 : { r : SegRes // r = rng 4 1360 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k170 : RBlkOk 1360 8 s170.val := bv s170
def s171 : { r : SegRes // r = rng 4 1368 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k171 : RBlkOk 1368 8 s171.val := bv s171
def s172 : { r : SegRes // r = rng 4 1376 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k172 : RBlkOk 1376 8 s172.val := bv s172
def s173 : { r : SegRes // r = rng 4 1384 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k173 : RBlkOk 1384 8 s173.val := bv s173
def s174 : { r : SegRes // r = rng 4 1392 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k174 : RBlkOk 1392 8 s174.val := bv s174
def s175 : { r : SegRes // r = rng 4 1400 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k175 : RBlkOk 1400 8 s175.val := bv s175
def bar_021 : PLift (RBlkOk 1344 8 s168.val ∧ RBlkOk 1352 8 s169.val ∧ RBlkOk 1360 8 s170.val ∧ RBlkOk 1368 8 s171.val ∧ RBlkOk 1376 8 s172.val ∧ RBlkOk 1384 8 s173.val ∧ RBlkOk 1392 8 s174.val ∧ RBlkOk 1400 8 s175.val) := ⟨⟨k168, k169, k170, k171, k172, k173, k174, k175⟩⟩
def s176 : { r : SegRes // r = rng 4 1408 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k176 : RBlkOk 1408 8 s176.val := bv s176
def s177 : { r : SegRes // r = rng 4 1416 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k177 : RBlkOk 1416 8 s177.val := bv s177
def s178 : { r : SegRes // r = rng 4 1424 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k178 : RBlkOk 1424 8 s178.val := bv s178
def s179 : { r : SegRes // r = rng 4 1432 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k179 : RBlkOk 1432 8 s179.val := bv s179
def s180 : { r : SegRes // r = rng 4 1440 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k180 : RBlkOk 1440 8 s180.val := bv s180
def s181 : { r : SegRes // r = rng 4 1448 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k181 : RBlkOk 1448 8 s181.val := bv s181
def s182 : { r : SegRes // r = rng 4 1456 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k182 : RBlkOk 1456 8 s182.val := bv s182
def s183 : { r : SegRes // r = rng 4 1464 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k183 : RBlkOk 1464 8 s183.val := bv s183
def bar_022 : PLift (RBlkOk 1408 8 s176.val ∧ RBlkOk 1416 8 s177.val ∧ RBlkOk 1424 8 s178.val ∧ RBlkOk 1432 8 s179.val ∧ RBlkOk 1440 8 s180.val ∧ RBlkOk 1448 8 s181.val ∧ RBlkOk 1456 8 s182.val ∧ RBlkOk 1464 8 s183.val) := ⟨⟨k176, k177, k178, k179, k180, k181, k182, k183⟩⟩
def s184 : { r : SegRes // r = rng 4 1472 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k184 : RBlkOk 1472 8 s184.val := bv s184
def s185 : { r : SegRes // r = rng 4 1480 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k185 : RBlkOk 1480 8 s185.val := bv s185
def s186 : { r : SegRes // r = rng 4 1488 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k186 : RBlkOk 1488 8 s186.val := bv s186
def s187 : { r : SegRes // r = rng 4 1496 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k187 : RBlkOk 1496 8 s187.val := bv s187
def s188 : { r : SegRes // r = rng 4 1504 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k188 : RBlkOk 1504 8 s188.val := bv s188
def s189 : { r : SegRes // r = rng 4 1512 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k189 : RBlkOk 1512 8 s189.val := bv s189
def s190 : { r : SegRes // r = rng 4 1520 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k190 : RBlkOk 1520 8 s190.val := bv s190
def s191 : { r : SegRes // r = rng 4 1528 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k191 : RBlkOk 1528 8 s191.val := bv s191
def bar_023 : PLift (RBlkOk 1472 8 s184.val ∧ RBlkOk 1480 8 s185.val ∧ RBlkOk 1488 8 s186.val ∧ RBlkOk 1496 8 s187.val ∧ RBlkOk 1504 8 s188.val ∧ RBlkOk 1512 8 s189.val ∧ RBlkOk 1520 8 s190.val ∧ RBlkOk 1528 8 s191.val) := ⟨⟨k184, k185, k186, k187, k188, k189, k190, k191⟩⟩
def s192 : { r : SegRes // r = rng 4 1536 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k192 : RBlkOk 1536 8 s192.val := bv s192
def s193 : { r : SegRes // r = rng 4 1544 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k193 : RBlkOk 1544 8 s193.val := bv s193
def s194 : { r : SegRes // r = rng 4 1552 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k194 : RBlkOk 1552 8 s194.val := bv s194
def s195 : { r : SegRes // r = rng 4 1560 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k195 : RBlkOk 1560 8 s195.val := bv s195
def s196 : { r : SegRes // r = rng 4 1568 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k196 : RBlkOk 1568 8 s196.val := bv s196
def s197 : { r : SegRes // r = rng 4 1576 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k197 : RBlkOk 1576 8 s197.val := bv s197
def s198 : { r : SegRes // r = rng 4 1584 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k198 : RBlkOk 1584 8 s198.val := bv s198
def s199 : { r : SegRes // r = rng 4 1592 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k199 : RBlkOk 1592 8 s199.val := bv s199
def bar_024 : PLift (RBlkOk 1536 8 s192.val ∧ RBlkOk 1544 8 s193.val ∧ RBlkOk 1552 8 s194.val ∧ RBlkOk 1560 8 s195.val ∧ RBlkOk 1568 8 s196.val ∧ RBlkOk 1576 8 s197.val ∧ RBlkOk 1584 8 s198.val ∧ RBlkOk 1592 8 s199.val) := ⟨⟨k192, k193, k194, k195, k196, k197, k198, k199⟩⟩
def s200 : { r : SegRes // r = rng 4 1600 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k200 : RBlkOk 1600 8 s200.val := bv s200
def s201 : { r : SegRes // r = rng 4 1608 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k201 : RBlkOk 1608 8 s201.val := bv s201
def s202 : { r : SegRes // r = rng 4 1616 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k202 : RBlkOk 1616 8 s202.val := bv s202
def s203 : { r : SegRes // r = rng 4 1624 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k203 : RBlkOk 1624 8 s203.val := bv s203
def s204 : { r : SegRes // r = rng 4 1632 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k204 : RBlkOk 1632 8 s204.val := bv s204
def s205 : { r : SegRes // r = rng 4 1640 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k205 : RBlkOk 1640 8 s205.val := bv s205
def s206 : { r : SegRes // r = rng 4 1648 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k206 : RBlkOk 1648 8 s206.val := bv s206
def s207 : { r : SegRes // r = rng 4 1656 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k207 : RBlkOk 1656 8 s207.val := bv s207
def bar_025 : PLift (RBlkOk 1600 8 s200.val ∧ RBlkOk 1608 8 s201.val ∧ RBlkOk 1616 8 s202.val ∧ RBlkOk 1624 8 s203.val ∧ RBlkOk 1632 8 s204.val ∧ RBlkOk 1640 8 s205.val ∧ RBlkOk 1648 8 s206.val ∧ RBlkOk 1656 8 s207.val) := ⟨⟨k200, k201, k202, k203, k204, k205, k206, k207⟩⟩
def s208 : { r : SegRes // r = rng 4 1664 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k208 : RBlkOk 1664 8 s208.val := bv s208
def s209 : { r : SegRes // r = rng 4 1672 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k209 : RBlkOk 1672 8 s209.val := bv s209
def s210 : { r : SegRes // r = rng 4 1680 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k210 : RBlkOk 1680 8 s210.val := bv s210
def s211 : { r : SegRes // r = rng 4 1688 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k211 : RBlkOk 1688 8 s211.val := bv s211
def s212 : { r : SegRes // r = rng 4 1696 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k212 : RBlkOk 1696 8 s212.val := bv s212
def s213 : { r : SegRes // r = rng 4 1704 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k213 : RBlkOk 1704 8 s213.val := bv s213
def s214 : { r : SegRes // r = rng 4 1712 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k214 : RBlkOk 1712 8 s214.val := bv s214
def s215 : { r : SegRes // r = rng 4 1720 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k215 : RBlkOk 1720 8 s215.val := bv s215
def bar_026 : PLift (RBlkOk 1664 8 s208.val ∧ RBlkOk 1672 8 s209.val ∧ RBlkOk 1680 8 s210.val ∧ RBlkOk 1688 8 s211.val ∧ RBlkOk 1696 8 s212.val ∧ RBlkOk 1704 8 s213.val ∧ RBlkOk 1712 8 s214.val ∧ RBlkOk 1720 8 s215.val) := ⟨⟨k208, k209, k210, k211, k212, k213, k214, k215⟩⟩
def s216 : { r : SegRes // r = rng 4 1728 5 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k216 : RBlkOk 1728 5 s216.val := bv s216
def s217 : { r : SegRes // r = rng 2 1733 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k217 : RBlkOk 1733 2 s217.val := bv s217
def s218 : { r : SegRes // r = rng 2 1735 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k218 : RBlkOk 1735 2 s218.val := bv s218
def s219 : { r : SegRes // r = rng 2 1737 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k219 : RBlkOk 1737 2 s219.val := bv s219
def s220 : { r : SegRes // r = rng 2 1739 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k220 : RBlkOk 1739 2 s220.val := bv s220
def s221 : { r : SegRes // r = rng 2 1741 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k221 : RBlkOk 1741 2 s221.val := bv s221
def s222 : { r : SegRes // r = rng 2 1743 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k222 : RBlkOk 1743 2 s222.val := bv s222
def s223 : { r : SegRes // r = rng 2 1745 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k223 : RBlkOk 1745 2 s223.val := bv s223
def bar_027 : PLift (RBlkOk 1728 5 s216.val ∧ RBlkOk 1733 2 s217.val ∧ RBlkOk 1735 2 s218.val ∧ RBlkOk 1737 2 s219.val ∧ RBlkOk 1739 2 s220.val ∧ RBlkOk 1741 2 s221.val ∧ RBlkOk 1743 2 s222.val ∧ RBlkOk 1745 2 s223.val) := ⟨⟨k216, k217, k218, k219, k220, k221, k222, k223⟩⟩
def s224 : { r : SegRes // r = rng 2 1747 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k224 : RBlkOk 1747 2 s224.val := bv s224
def s225 : { r : SegRes // r = rng 2 1749 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k225 : RBlkOk 1749 2 s225.val := bv s225
def s226 : { r : SegRes // r = rng 2 1751 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k226 : RBlkOk 1751 2 s226.val := bv s226
def s227 : { r : SegRes // r = rng 2 1753 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k227 : RBlkOk 1753 2 s227.val := bv s227
def s228 : { r : SegRes // r = rng 2 1755 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k228 : RBlkOk 1755 2 s228.val := bv s228
def s229 : { r : SegRes // r = rng 2 1757 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k229 : RBlkOk 1757 2 s229.val := bv s229
def s230 : { r : SegRes // r = rng 2 1759 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k230 : RBlkOk 1759 2 s230.val := bv s230
def s231 : { r : SegRes // r = rng 2 1761 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k231 : RBlkOk 1761 2 s231.val := bv s231
def bar_028 : PLift (RBlkOk 1747 2 s224.val ∧ RBlkOk 1749 2 s225.val ∧ RBlkOk 1751 2 s226.val ∧ RBlkOk 1753 2 s227.val ∧ RBlkOk 1755 2 s228.val ∧ RBlkOk 1757 2 s229.val ∧ RBlkOk 1759 2 s230.val ∧ RBlkOk 1761 2 s231.val) := ⟨⟨k224, k225, k226, k227, k228, k229, k230, k231⟩⟩
def s232 : { r : SegRes // r = rng 2 1763 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k232 : RBlkOk 1763 2 s232.val := bv s232
def s233 : { r : SegRes // r = rng 2 1765 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k233 : RBlkOk 1765 2 s233.val := bv s233
def s234 : { r : SegRes // r = rng 2 1767 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k234 : RBlkOk 1767 2 s234.val := bv s234
def s235 : { r : SegRes // r = rng 2 1769 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k235 : RBlkOk 1769 2 s235.val := bv s235
def s236 : { r : SegRes // r = rng 2 1771 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k236 : RBlkOk 1771 2 s236.val := bv s236
def s237 : { r : SegRes // r = rng 2 1773 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k237 : RBlkOk 1773 2 s237.val := bv s237
def s238 : { r : SegRes // r = rng 2 1775 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k238 : RBlkOk 1775 2 s238.val := bv s238
def s239 : { r : SegRes // r = rng 2 1777 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k239 : RBlkOk 1777 2 s239.val := bv s239
def bar_029 : PLift (RBlkOk 1763 2 s232.val ∧ RBlkOk 1765 2 s233.val ∧ RBlkOk 1767 2 s234.val ∧ RBlkOk 1769 2 s235.val ∧ RBlkOk 1771 2 s236.val ∧ RBlkOk 1773 2 s237.val ∧ RBlkOk 1775 2 s238.val ∧ RBlkOk 1777 2 s239.val) := ⟨⟨k232, k233, k234, k235, k236, k237, k238, k239⟩⟩
def s240 : { r : SegRes // r = rng 2 1779 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k240 : RBlkOk 1779 2 s240.val := bv s240
def s241 : { r : SegRes // r = rng 2 1781 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k241 : RBlkOk 1781 2 s241.val := bv s241
def s242 : { r : SegRes // r = rng 2 1783 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k242 : RBlkOk 1783 2 s242.val := bv s242
def s243 : { r : SegRes // r = rng 2 1785 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k243 : RBlkOk 1785 2 s243.val := bv s243
def s244 : { r : SegRes // r = rng 2 1787 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k244 : RBlkOk 1787 2 s244.val := bv s244
def s245 : { r : SegRes // r = rng 2 1789 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k245 : RBlkOk 1789 2 s245.val := bv s245
def s246 : { r : SegRes // r = rng 2 1791 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k246 : RBlkOk 1791 2 s246.val := bv s246
def s247 : { r : SegRes // r = rng 2 1793 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k247 : RBlkOk 1793 2 s247.val := bv s247
def bar_030 : PLift (RBlkOk 1779 2 s240.val ∧ RBlkOk 1781 2 s241.val ∧ RBlkOk 1783 2 s242.val ∧ RBlkOk 1785 2 s243.val ∧ RBlkOk 1787 2 s244.val ∧ RBlkOk 1789 2 s245.val ∧ RBlkOk 1791 2 s246.val ∧ RBlkOk 1793 2 s247.val) := ⟨⟨k240, k241, k242, k243, k244, k245, k246, k247⟩⟩
def s248 : { r : SegRes // r = rng 2 1795 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k248 : RBlkOk 1795 2 s248.val := bv s248
def s249 : { r : SegRes // r = rng 2 1797 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k249 : RBlkOk 1797 2 s249.val := bv s249
def s250 : { r : SegRes // r = rng 2 1799 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k250 : RBlkOk 1799 2 s250.val := bv s250
def s251 : { r : SegRes // r = rng 2 1801 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k251 : RBlkOk 1801 2 s251.val := bv s251
def s252 : { r : SegRes // r = rng 2 1803 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k252 : RBlkOk 1803 2 s252.val := bv s252
def s253 : { r : SegRes // r = rng 2 1805 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k253 : RBlkOk 1805 2 s253.val := bv s253
def s254 : { r : SegRes // r = rng 2 1807 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k254 : RBlkOk 1807 2 s254.val := bv s254
def s255 : { r : SegRes // r = rng 2 1809 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k255 : RBlkOk 1809 2 s255.val := bv s255
def bar_031 : PLift (RBlkOk 1795 2 s248.val ∧ RBlkOk 1797 2 s249.val ∧ RBlkOk 1799 2 s250.val ∧ RBlkOk 1801 2 s251.val ∧ RBlkOk 1803 2 s252.val ∧ RBlkOk 1805 2 s253.val ∧ RBlkOk 1807 2 s254.val ∧ RBlkOk 1809 2 s255.val) := ⟨⟨k248, k249, k250, k251, k252, k253, k254, k255⟩⟩
def s256 : { r : SegRes // r = rng 2 1811 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k256 : RBlkOk 1811 2 s256.val := bv s256
def s257 : { r : SegRes // r = rng 2 1813 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k257 : RBlkOk 1813 2 s257.val := bv s257
def s258 : { r : SegRes // r = rng 2 1815 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k258 : RBlkOk 1815 2 s258.val := bv s258
def s259 : { r : SegRes // r = rng 2 1817 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k259 : RBlkOk 1817 2 s259.val := bv s259
def s260 : { r : SegRes // r = rng 2 1819 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k260 : RBlkOk 1819 2 s260.val := bv s260
def s261 : { r : SegRes // r = rng 2 1821 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k261 : RBlkOk 1821 2 s261.val := bv s261
def s262 : { r : SegRes // r = rng 2 1823 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k262 : RBlkOk 1823 2 s262.val := bv s262
def s263 : { r : SegRes // r = rng 2 1825 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k263 : RBlkOk 1825 2 s263.val := bv s263
def bar_032 : PLift (RBlkOk 1811 2 s256.val ∧ RBlkOk 1813 2 s257.val ∧ RBlkOk 1815 2 s258.val ∧ RBlkOk 1817 2 s259.val ∧ RBlkOk 1819 2 s260.val ∧ RBlkOk 1821 2 s261.val ∧ RBlkOk 1823 2 s262.val ∧ RBlkOk 1825 2 s263.val) := ⟨⟨k256, k257, k258, k259, k260, k261, k262, k263⟩⟩
def s264 : { r : SegRes // r = rng 2 1827 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k264 : RBlkOk 1827 2 s264.val := bv s264
def s265 : { r : SegRes // r = rng 2 1829 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k265 : RBlkOk 1829 2 s265.val := bv s265
def s266 : { r : SegRes // r = rng 2 1831 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k266 : RBlkOk 1831 2 s266.val := bv s266
def s267 : { r : SegRes // r = rng 2 1833 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k267 : RBlkOk 1833 2 s267.val := bv s267
def s268 : { r : SegRes // r = rng 2 1835 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k268 : RBlkOk 1835 2 s268.val := bv s268
def s269 : { r : SegRes // r = rng 2 1837 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k269 : RBlkOk 1837 2 s269.val := bv s269
def s270 : { r : SegRes // r = rng 2 1839 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k270 : RBlkOk 1839 2 s270.val := bv s270
def s271 : { r : SegRes // r = rng 2 1841 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k271 : RBlkOk 1841 2 s271.val := bv s271
def bar_033 : PLift (RBlkOk 1827 2 s264.val ∧ RBlkOk 1829 2 s265.val ∧ RBlkOk 1831 2 s266.val ∧ RBlkOk 1833 2 s267.val ∧ RBlkOk 1835 2 s268.val ∧ RBlkOk 1837 2 s269.val ∧ RBlkOk 1839 2 s270.val ∧ RBlkOk 1841 2 s271.val) := ⟨⟨k264, k265, k266, k267, k268, k269, k270, k271⟩⟩
def s272 : { r : SegRes // r = rng 2 1843 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k272 : RBlkOk 1843 2 s272.val := bv s272
def s273 : { r : SegRes // r = rng 2 1845 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k273 : RBlkOk 1845 2 s273.val := bv s273
def s274 : { r : SegRes // r = rng 2 1847 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k274 : RBlkOk 1847 2 s274.val := bv s274
def s275 : { r : SegRes // r = rng 2 1849 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k275 : RBlkOk 1849 2 s275.val := bv s275
def s276 : { r : SegRes // r = rng 2 1851 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k276 : RBlkOk 1851 2 s276.val := bv s276
def s277 : { r : SegRes // r = rng 2 1853 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k277 : RBlkOk 1853 2 s277.val := bv s277
def s278 : { r : SegRes // r = rng 2 1855 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k278 : RBlkOk 1855 2 s278.val := bv s278
def s279 : { r : SegRes // r = rng 2 1857 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k279 : RBlkOk 1857 2 s279.val := bv s279
def bar_034 : PLift (RBlkOk 1843 2 s272.val ∧ RBlkOk 1845 2 s273.val ∧ RBlkOk 1847 2 s274.val ∧ RBlkOk 1849 2 s275.val ∧ RBlkOk 1851 2 s276.val ∧ RBlkOk 1853 2 s277.val ∧ RBlkOk 1855 2 s278.val ∧ RBlkOk 1857 2 s279.val) := ⟨⟨k272, k273, k274, k275, k276, k277, k278, k279⟩⟩
def s280 : { r : SegRes // r = rng 2 1859 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k280 : RBlkOk 1859 2 s280.val := bv s280
def s281 : { r : SegRes // r = rng 2 1861 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k281 : RBlkOk 1861 2 s281.val := bv s281
def s282 : { r : SegRes // r = rng 2 1863 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k282 : RBlkOk 1863 2 s282.val := bv s282
def s283 : { r : SegRes // r = rng 2 1865 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k283 : RBlkOk 1865 2 s283.val := bv s283
def s284 : { r : SegRes // r = rng 2 1867 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k284 : RBlkOk 1867 2 s284.val := bv s284
def s285 : { r : SegRes // r = rng 2 1869 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k285 : RBlkOk 1869 2 s285.val := bv s285
def s286 : { r : SegRes // r = rng 2 1871 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k286 : RBlkOk 1871 2 s286.val := bv s286
def s287 : { r : SegRes // r = rng 2 1873 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k287 : RBlkOk 1873 2 s287.val := bv s287
def bar_035 : PLift (RBlkOk 1859 2 s280.val ∧ RBlkOk 1861 2 s281.val ∧ RBlkOk 1863 2 s282.val ∧ RBlkOk 1865 2 s283.val ∧ RBlkOk 1867 2 s284.val ∧ RBlkOk 1869 2 s285.val ∧ RBlkOk 1871 2 s286.val ∧ RBlkOk 1873 2 s287.val) := ⟨⟨k280, k281, k282, k283, k284, k285, k286, k287⟩⟩
def s288 : { r : SegRes // r = rng 2 1875 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k288 : RBlkOk 1875 2 s288.val := bv s288
def s289 : { r : SegRes // r = rng 2 1877 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k289 : RBlkOk 1877 2 s289.val := bv s289
def s290 : { r : SegRes // r = rng 2 1879 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k290 : RBlkOk 1879 2 s290.val := bv s290
def s291 : { r : SegRes // r = rng 2 1881 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k291 : RBlkOk 1881 2 s291.val := bv s291
def s292 : { r : SegRes // r = rng 2 1883 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k292 : RBlkOk 1883 2 s292.val := bv s292
def s293 : { r : SegRes // r = rng 2 1885 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k293 : RBlkOk 1885 2 s293.val := bv s293
def s294 : { r : SegRes // r = rng 2 1887 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k294 : RBlkOk 1887 2 s294.val := bv s294
def s295 : { r : SegRes // r = rng 2 1889 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k295 : RBlkOk 1889 2 s295.val := bv s295
def bar_036 : PLift (RBlkOk 1875 2 s288.val ∧ RBlkOk 1877 2 s289.val ∧ RBlkOk 1879 2 s290.val ∧ RBlkOk 1881 2 s291.val ∧ RBlkOk 1883 2 s292.val ∧ RBlkOk 1885 2 s293.val ∧ RBlkOk 1887 2 s294.val ∧ RBlkOk 1889 2 s295.val) := ⟨⟨k288, k289, k290, k291, k292, k293, k294, k295⟩⟩
def s296 : { r : SegRes // r = rng 2 1891 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k296 : RBlkOk 1891 2 s296.val := bv s296
def s297 : { r : SegRes // r = rng 2 1893 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k297 : RBlkOk 1893 2 s297.val := bv s297
def s298 : { r : SegRes // r = rng 2 1895 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k298 : RBlkOk 1895 2 s298.val := bv s298
def s299 : { r : SegRes // r = rng 2 1897 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k299 : RBlkOk 1897 2 s299.val := bv s299
def s300 : { r : SegRes // r = rng 2 1899 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k300 : RBlkOk 1899 2 s300.val := bv s300
def s301 : { r : SegRes // r = rng 2 1901 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k301 : RBlkOk 1901 2 s301.val := bv s301
def s302 : { r : SegRes // r = rng 2 1903 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k302 : RBlkOk 1903 2 s302.val := bv s302
def s303 : { r : SegRes // r = rng 2 1905 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k303 : RBlkOk 1905 2 s303.val := bv s303
def bar_037 : PLift (RBlkOk 1891 2 s296.val ∧ RBlkOk 1893 2 s297.val ∧ RBlkOk 1895 2 s298.val ∧ RBlkOk 1897 2 s299.val ∧ RBlkOk 1899 2 s300.val ∧ RBlkOk 1901 2 s301.val ∧ RBlkOk 1903 2 s302.val ∧ RBlkOk 1905 2 s303.val) := ⟨⟨k296, k297, k298, k299, k300, k301, k302, k303⟩⟩
def s304 : { r : SegRes // r = rng 2 1907 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k304 : RBlkOk 1907 2 s304.val := bv s304
def s305 : { r : SegRes // r = rng 2 1909 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k305 : RBlkOk 1909 2 s305.val := bv s305
def s306 : { r : SegRes // r = rng 2 1911 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k306 : RBlkOk 1911 2 s306.val := bv s306
def s307 : { r : SegRes // r = rng 2 1913 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k307 : RBlkOk 1913 2 s307.val := bv s307
def s308 : { r : SegRes // r = rng 2 1915 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k308 : RBlkOk 1915 2 s308.val := bv s308
def s309 : { r : SegRes // r = rng 2 1917 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k309 : RBlkOk 1917 2 s309.val := bv s309
def s310 : { r : SegRes // r = rng 2 1919 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k310 : RBlkOk 1919 2 s310.val := bv s310
def s311 : { r : SegRes // r = rng 2 1921 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k311 : RBlkOk 1921 2 s311.val := bv s311
def bar_038 : PLift (RBlkOk 1907 2 s304.val ∧ RBlkOk 1909 2 s305.val ∧ RBlkOk 1911 2 s306.val ∧ RBlkOk 1913 2 s307.val ∧ RBlkOk 1915 2 s308.val ∧ RBlkOk 1917 2 s309.val ∧ RBlkOk 1919 2 s310.val ∧ RBlkOk 1921 2 s311.val) := ⟨⟨k304, k305, k306, k307, k308, k309, k310, k311⟩⟩
def s312 : { r : SegRes // r = rng 2 1923 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k312 : RBlkOk 1923 2 s312.val := bv s312
def s313 : { r : SegRes // r = rng 2 1925 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k313 : RBlkOk 1925 2 s313.val := bv s313
def s314 : { r : SegRes // r = rng 2 1927 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k314 : RBlkOk 1927 2 s314.val := bv s314
def s315 : { r : SegRes // r = rng 2 1929 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k315 : RBlkOk 1929 2 s315.val := bv s315
def s316 : { r : SegRes // r = rng 2 1931 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k316 : RBlkOk 1931 2 s316.val := bv s316
def s317 : { r : SegRes // r = rng 2 1933 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k317 : RBlkOk 1933 2 s317.val := bv s317
def s318 : { r : SegRes // r = rng 2 1935 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k318 : RBlkOk 1935 2 s318.val := bv s318
def s319 : { r : SegRes // r = rng 2 1937 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k319 : RBlkOk 1937 2 s319.val := bv s319
def bar_039 : PLift (RBlkOk 1923 2 s312.val ∧ RBlkOk 1925 2 s313.val ∧ RBlkOk 1927 2 s314.val ∧ RBlkOk 1929 2 s315.val ∧ RBlkOk 1931 2 s316.val ∧ RBlkOk 1933 2 s317.val ∧ RBlkOk 1935 2 s318.val ∧ RBlkOk 1937 2 s319.val) := ⟨⟨k312, k313, k314, k315, k316, k317, k318, k319⟩⟩
def s320 : { r : SegRes // r = rng 2 1939 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k320 : RBlkOk 1939 2 s320.val := bv s320
def s321 : { r : SegRes // r = rng 2 1941 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k321 : RBlkOk 1941 2 s321.val := bv s321
def s322 : { r : SegRes // r = rng 2 1943 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k322 : RBlkOk 1943 2 s322.val := bv s322
def s323 : { r : SegRes // r = rng 2 1945 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k323 : RBlkOk 1945 2 s323.val := bv s323
def s324 : { r : SegRes // r = rng 2 1947 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k324 : RBlkOk 1947 2 s324.val := bv s324
def s325 : { r : SegRes // r = rng 2 1949 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k325 : RBlkOk 1949 2 s325.val := bv s325
def s326 : { r : SegRes // r = rng 2 1951 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k326 : RBlkOk 1951 2 s326.val := bv s326
def s327 : { r : SegRes // r = rng 2 1953 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k327 : RBlkOk 1953 2 s327.val := bv s327
def bar_040 : PLift (RBlkOk 1939 2 s320.val ∧ RBlkOk 1941 2 s321.val ∧ RBlkOk 1943 2 s322.val ∧ RBlkOk 1945 2 s323.val ∧ RBlkOk 1947 2 s324.val ∧ RBlkOk 1949 2 s325.val ∧ RBlkOk 1951 2 s326.val ∧ RBlkOk 1953 2 s327.val) := ⟨⟨k320, k321, k322, k323, k324, k325, k326, k327⟩⟩
def s328 : { r : SegRes // r = rng 2 1955 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k328 : RBlkOk 1955 2 s328.val := bv s328
def s329 : { r : SegRes // r = rng 2 1957 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k329 : RBlkOk 1957 2 s329.val := bv s329
def s330 : { r : SegRes // r = rng 2 1959 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k330 : RBlkOk 1959 2 s330.val := bv s330
def s331 : { r : SegRes // r = rng 2 1961 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k331 : RBlkOk 1961 2 s331.val := bv s331
def s332 : { r : SegRes // r = rng 2 1963 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k332 : RBlkOk 1963 2 s332.val := bv s332
def s333 : { r : SegRes // r = rng 2 1965 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k333 : RBlkOk 1965 2 s333.val := bv s333
def s334 : { r : SegRes // r = rng 2 1967 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k334 : RBlkOk 1967 2 s334.val := bv s334
def s335 : { r : SegRes // r = rng 2 1969 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k335 : RBlkOk 1969 2 s335.val := bv s335
def bar_041 : PLift (RBlkOk 1955 2 s328.val ∧ RBlkOk 1957 2 s329.val ∧ RBlkOk 1959 2 s330.val ∧ RBlkOk 1961 2 s331.val ∧ RBlkOk 1963 2 s332.val ∧ RBlkOk 1965 2 s333.val ∧ RBlkOk 1967 2 s334.val ∧ RBlkOk 1969 2 s335.val) := ⟨⟨k328, k329, k330, k331, k332, k333, k334, k335⟩⟩
def s336 : { r : SegRes // r = rng 2 1971 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k336 : RBlkOk 1971 2 s336.val := bv s336
def s337 : { r : SegRes // r = rng 2 1973 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k337 : RBlkOk 1973 2 s337.val := bv s337
def s338 : { r : SegRes // r = rng 2 1975 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k338 : RBlkOk 1975 2 s338.val := bv s338
def s339 : { r : SegRes // r = rng 2 1977 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k339 : RBlkOk 1977 2 s339.val := bv s339
def s340 : { r : SegRes // r = rng 2 1979 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k340 : RBlkOk 1979 2 s340.val := bv s340
def s341 : { r : SegRes // r = rng 2 1981 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k341 : RBlkOk 1981 2 s341.val := bv s341
def s342 : { r : SegRes // r = rng 2 1983 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k342 : RBlkOk 1983 2 s342.val := bv s342
def s343 : { r : SegRes // r = rng 2 1985 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k343 : RBlkOk 1985 2 s343.val := bv s343
def bar_042 : PLift (RBlkOk 1971 2 s336.val ∧ RBlkOk 1973 2 s337.val ∧ RBlkOk 1975 2 s338.val ∧ RBlkOk 1977 2 s339.val ∧ RBlkOk 1979 2 s340.val ∧ RBlkOk 1981 2 s341.val ∧ RBlkOk 1983 2 s342.val ∧ RBlkOk 1985 2 s343.val) := ⟨⟨k336, k337, k338, k339, k340, k341, k342, k343⟩⟩
def s344 : { r : SegRes // r = rng 2 1987 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k344 : RBlkOk 1987 2 s344.val := bv s344
def s345 : { r : SegRes // r = rng 2 1989 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k345 : RBlkOk 1989 2 s345.val := bv s345
def s346 : { r : SegRes // r = rng 2 1991 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k346 : RBlkOk 1991 2 s346.val := bv s346
def s347 : { r : SegRes // r = rng 2 1993 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k347 : RBlkOk 1993 2 s347.val := bv s347
def s348 : { r : SegRes // r = rng 2 1995 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k348 : RBlkOk 1995 2 s348.val := bv s348
def s349 : { r : SegRes // r = rng 2 1997 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k349 : RBlkOk 1997 2 s349.val := bv s349
def s350 : { r : SegRes // r = rng 2 1999 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k350 : RBlkOk 1999 2 s350.val := bv s350
def s351 : { r : SegRes // r = rng 2 2001 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k351 : RBlkOk 2001 2 s351.val := bv s351
def bar_043 : PLift (RBlkOk 1987 2 s344.val ∧ RBlkOk 1989 2 s345.val ∧ RBlkOk 1991 2 s346.val ∧ RBlkOk 1993 2 s347.val ∧ RBlkOk 1995 2 s348.val ∧ RBlkOk 1997 2 s349.val ∧ RBlkOk 1999 2 s350.val ∧ RBlkOk 2001 2 s351.val) := ⟨⟨k344, k345, k346, k347, k348, k349, k350, k351⟩⟩
def s352 : { r : SegRes // r = rng 2 2003 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k352 : RBlkOk 2003 2 s352.val := bv s352
def s353 : { r : SegRes // r = rng 2 2005 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k353 : RBlkOk 2005 2 s353.val := bv s353
def s354 : { r : SegRes // r = rng 2 2007 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k354 : RBlkOk 2007 2 s354.val := bv s354
def s355 : { r : SegRes // r = rng 2 2009 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k355 : RBlkOk 2009 2 s355.val := bv s355
def s356 : { r : SegRes // r = rng 2 2011 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k356 : RBlkOk 2011 2 s356.val := bv s356
def s357 : { r : SegRes // r = rng 2 2013 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k357 : RBlkOk 2013 2 s357.val := bv s357
def s358 : { r : SegRes // r = rng 2 2015 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k358 : RBlkOk 2015 2 s358.val := bv s358
def s359 : { r : SegRes // r = rng 2 2017 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k359 : RBlkOk 2017 2 s359.val := bv s359
def bar_044 : PLift (RBlkOk 2003 2 s352.val ∧ RBlkOk 2005 2 s353.val ∧ RBlkOk 2007 2 s354.val ∧ RBlkOk 2009 2 s355.val ∧ RBlkOk 2011 2 s356.val ∧ RBlkOk 2013 2 s357.val ∧ RBlkOk 2015 2 s358.val ∧ RBlkOk 2017 2 s359.val) := ⟨⟨k352, k353, k354, k355, k356, k357, k358, k359⟩⟩
def s360 : { r : SegRes // r = rng 2 2019 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k360 : RBlkOk 2019 2 s360.val := bv s360
def s361 : { r : SegRes // r = rng 2 2021 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k361 : RBlkOk 2021 2 s361.val := bv s361
def s362 : { r : SegRes // r = rng 2 2023 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k362 : RBlkOk 2023 2 s362.val := bv s362
def s363 : { r : SegRes // r = rng 2 2025 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k363 : RBlkOk 2025 2 s363.val := bv s363
def s364 : { r : SegRes // r = rng 2 2027 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k364 : RBlkOk 2027 2 s364.val := bv s364
def s365 : { r : SegRes // r = rng 2 2029 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k365 : RBlkOk 2029 2 s365.val := bv s365
def s366 : { r : SegRes // r = rng 2 2031 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k366 : RBlkOk 2031 2 s366.val := bv s366
def s367 : { r : SegRes // r = rng 2 2033 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k367 : RBlkOk 2033 2 s367.val := bv s367
def bar_045 : PLift (RBlkOk 2019 2 s360.val ∧ RBlkOk 2021 2 s361.val ∧ RBlkOk 2023 2 s362.val ∧ RBlkOk 2025 2 s363.val ∧ RBlkOk 2027 2 s364.val ∧ RBlkOk 2029 2 s365.val ∧ RBlkOk 2031 2 s366.val ∧ RBlkOk 2033 2 s367.val) := ⟨⟨k360, k361, k362, k363, k364, k365, k366, k367⟩⟩
def s368 : { r : SegRes // r = rng 2 2035 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k368 : RBlkOk 2035 2 s368.val := bv s368
def s369 : { r : SegRes // r = rng 2 2037 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k369 : RBlkOk 2037 2 s369.val := bv s369
def s370 : { r : SegRes // r = rng 2 2039 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k370 : RBlkOk 2039 2 s370.val := bv s370
def s371 : { r : SegRes // r = rng 2 2041 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k371 : RBlkOk 2041 2 s371.val := bv s371
def s372 : { r : SegRes // r = rng 2 2043 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k372 : RBlkOk 2043 2 s372.val := bv s372
def s373 : { r : SegRes // r = rng 2 2045 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k373 : RBlkOk 2045 2 s373.val := bv s373
def s374 : { r : SegRes // r = rng 2 2047 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k374 : RBlkOk 2047 2 s374.val := bv s374
def s375 : { r : SegRes // r = rng 2 2049 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k375 : RBlkOk 2049 2 s375.val := bv s375
def bar_046 : PLift (RBlkOk 2035 2 s368.val ∧ RBlkOk 2037 2 s369.val ∧ RBlkOk 2039 2 s370.val ∧ RBlkOk 2041 2 s371.val ∧ RBlkOk 2043 2 s372.val ∧ RBlkOk 2045 2 s373.val ∧ RBlkOk 2047 2 s374.val ∧ RBlkOk 2049 2 s375.val) := ⟨⟨k368, k369, k370, k371, k372, k373, k374, k375⟩⟩
def s376 : { r : SegRes // r = rng 2 2051 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k376 : RBlkOk 2051 2 s376.val := bv s376
def s377 : { r : SegRes // r = rng 2 2053 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k377 : RBlkOk 2053 2 s377.val := bv s377
def s378 : { r : SegRes // r = rng 2 2055 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k378 : RBlkOk 2055 2 s378.val := bv s378
def s379 : { r : SegRes // r = rng 2 2057 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k379 : RBlkOk 2057 2 s379.val := bv s379
def s380 : { r : SegRes // r = rng 2 2059 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k380 : RBlkOk 2059 2 s380.val := bv s380
def s381 : { r : SegRes // r = rng 2 2061 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k381 : RBlkOk 2061 2 s381.val := bv s381
def s382 : { r : SegRes // r = rng 2 2063 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k382 : RBlkOk 2063 2 s382.val := bv s382
def s383 : { r : SegRes // r = rng 2 2065 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k383 : RBlkOk 2065 2 s383.val := bv s383
def bar_047 : PLift (RBlkOk 2051 2 s376.val ∧ RBlkOk 2053 2 s377.val ∧ RBlkOk 2055 2 s378.val ∧ RBlkOk 2057 2 s379.val ∧ RBlkOk 2059 2 s380.val ∧ RBlkOk 2061 2 s381.val ∧ RBlkOk 2063 2 s382.val ∧ RBlkOk 2065 2 s383.val) := ⟨⟨k376, k377, k378, k379, k380, k381, k382, k383⟩⟩
def s384 : { r : SegRes // r = rng 2 2067 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k384 : RBlkOk 2067 2 s384.val := bv s384
def s385 : { r : SegRes // r = rng 2 2069 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k385 : RBlkOk 2069 2 s385.val := bv s385
def s386 : { r : SegRes // r = rng 2 2071 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k386 : RBlkOk 2071 2 s386.val := bv s386
def s387 : { r : SegRes // r = rng 2 2073 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k387 : RBlkOk 2073 2 s387.val := bv s387
def s388 : { r : SegRes // r = rng 2 2075 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k388 : RBlkOk 2075 2 s388.val := bv s388
def s389 : { r : SegRes // r = rng 2 2077 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k389 : RBlkOk 2077 2 s389.val := bv s389
def s390 : { r : SegRes // r = rng 2 2079 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k390 : RBlkOk 2079 2 s390.val := bv s390
def s391 : { r : SegRes // r = rng 2 2081 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k391 : RBlkOk 2081 2 s391.val := bv s391
def bar_048 : PLift (RBlkOk 2067 2 s384.val ∧ RBlkOk 2069 2 s385.val ∧ RBlkOk 2071 2 s386.val ∧ RBlkOk 2073 2 s387.val ∧ RBlkOk 2075 2 s388.val ∧ RBlkOk 2077 2 s389.val ∧ RBlkOk 2079 2 s390.val ∧ RBlkOk 2081 2 s391.val) := ⟨⟨k384, k385, k386, k387, k388, k389, k390, k391⟩⟩
def s392 : { r : SegRes // r = rng 2 2083 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k392 : RBlkOk 2083 2 s392.val := bv s392
def s393 : { r : SegRes // r = rng 2 2085 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k393 : RBlkOk 2085 2 s393.val := bv s393
def s394 : { r : SegRes // r = rng 2 2087 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k394 : RBlkOk 2087 2 s394.val := bv s394
def s395 : { r : SegRes // r = rng 2 2089 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k395 : RBlkOk 2089 2 s395.val := bv s395
def s396 : { r : SegRes // r = rng 2 2091 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k396 : RBlkOk 2091 2 s396.val := bv s396
def s397 : { r : SegRes // r = rng 2 2093 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k397 : RBlkOk 2093 2 s397.val := bv s397
def s398 : { r : SegRes // r = rng 2 2095 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k398 : RBlkOk 2095 2 s398.val := bv s398
def s399 : { r : SegRes // r = rng 2 2097 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k399 : RBlkOk 2097 2 s399.val := bv s399
def bar_049 : PLift (RBlkOk 2083 2 s392.val ∧ RBlkOk 2085 2 s393.val ∧ RBlkOk 2087 2 s394.val ∧ RBlkOk 2089 2 s395.val ∧ RBlkOk 2091 2 s396.val ∧ RBlkOk 2093 2 s397.val ∧ RBlkOk 2095 2 s398.val ∧ RBlkOk 2097 2 s399.val) := ⟨⟨k392, k393, k394, k395, k396, k397, k398, k399⟩⟩
def s400 : { r : SegRes // r = rng 2 2099 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k400 : RBlkOk 2099 2 s400.val := bv s400
def s401 : { r : SegRes // r = rng 2 2101 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k401 : RBlkOk 2101 2 s401.val := bv s401
def s402 : { r : SegRes // r = rng 2 2103 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k402 : RBlkOk 2103 2 s402.val := bv s402
def s403 : { r : SegRes // r = rng 2 2105 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k403 : RBlkOk 2105 2 s403.val := bv s403
def s404 : { r : SegRes // r = rng 2 2107 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k404 : RBlkOk 2107 2 s404.val := bv s404
def s405 : { r : SegRes // r = rng 2 2109 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k405 : RBlkOk 2109 2 s405.val := bv s405
def s406 : { r : SegRes // r = rng 2 2111 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k406 : RBlkOk 2111 2 s406.val := bv s406
def s407 : { r : SegRes // r = rng 2 2113 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k407 : RBlkOk 2113 2 s407.val := bv s407
def bar_050 : PLift (RBlkOk 2099 2 s400.val ∧ RBlkOk 2101 2 s401.val ∧ RBlkOk 2103 2 s402.val ∧ RBlkOk 2105 2 s403.val ∧ RBlkOk 2107 2 s404.val ∧ RBlkOk 2109 2 s405.val ∧ RBlkOk 2111 2 s406.val ∧ RBlkOk 2113 2 s407.val) := ⟨⟨k400, k401, k402, k403, k404, k405, k406, k407⟩⟩
def s408 : { r : SegRes // r = rng 2 2115 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k408 : RBlkOk 2115 2 s408.val := bv s408
def s409 : { r : SegRes // r = rng 2 2117 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k409 : RBlkOk 2117 2 s409.val := bv s409
def s410 : { r : SegRes // r = rng 2 2119 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k410 : RBlkOk 2119 2 s410.val := bv s410
def s411 : { r : SegRes // r = rng 2 2121 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k411 : RBlkOk 2121 2 s411.val := bv s411
def s412 : { r : SegRes // r = rng 2 2123 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k412 : RBlkOk 2123 2 s412.val := bv s412
def s413 : { r : SegRes // r = rng 2 2125 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k413 : RBlkOk 2125 2 s413.val := bv s413
def s414 : { r : SegRes // r = rng 2 2127 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k414 : RBlkOk 2127 2 s414.val := bv s414
def s415 : { r : SegRes // r = rng 2 2129 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k415 : RBlkOk 2129 2 s415.val := bv s415
def bar_051 : PLift (RBlkOk 2115 2 s408.val ∧ RBlkOk 2117 2 s409.val ∧ RBlkOk 2119 2 s410.val ∧ RBlkOk 2121 2 s411.val ∧ RBlkOk 2123 2 s412.val ∧ RBlkOk 2125 2 s413.val ∧ RBlkOk 2127 2 s414.val ∧ RBlkOk 2129 2 s415.val) := ⟨⟨k408, k409, k410, k411, k412, k413, k414, k415⟩⟩
def s416 : { r : SegRes // r = rng 2 2131 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k416 : RBlkOk 2131 2 s416.val := bv s416
def s417 : { r : SegRes // r = rng 2 2133 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k417 : RBlkOk 2133 2 s417.val := bv s417
def s418 : { r : SegRes // r = rng 2 2135 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k418 : RBlkOk 2135 2 s418.val := bv s418
def s419 : { r : SegRes // r = rng 2 2137 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k419 : RBlkOk 2137 2 s419.val := bv s419
def s420 : { r : SegRes // r = rng 2 2139 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k420 : RBlkOk 2139 2 s420.val := bv s420
def s421 : { r : SegRes // r = rng 2 2141 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k421 : RBlkOk 2141 2 s421.val := bv s421
def s422 : { r : SegRes // r = rng 2 2143 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k422 : RBlkOk 2143 2 s422.val := bv s422
def s423 : { r : SegRes // r = rng 2 2145 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k423 : RBlkOk 2145 2 s423.val := bv s423
def bar_052 : PLift (RBlkOk 2131 2 s416.val ∧ RBlkOk 2133 2 s417.val ∧ RBlkOk 2135 2 s418.val ∧ RBlkOk 2137 2 s419.val ∧ RBlkOk 2139 2 s420.val ∧ RBlkOk 2141 2 s421.val ∧ RBlkOk 2143 2 s422.val ∧ RBlkOk 2145 2 s423.val) := ⟨⟨k416, k417, k418, k419, k420, k421, k422, k423⟩⟩
def s424 : { r : SegRes // r = rng 2 2147 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k424 : RBlkOk 2147 2 s424.val := bv s424
def s425 : { r : SegRes // r = rng 2 2149 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k425 : RBlkOk 2149 2 s425.val := bv s425
def s426 : { r : SegRes // r = rng 2 2151 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k426 : RBlkOk 2151 2 s426.val := bv s426
def s427 : { r : SegRes // r = rng 2 2153 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k427 : RBlkOk 2153 2 s427.val := bv s427
def s428 : { r : SegRes // r = rng 2 2155 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k428 : RBlkOk 2155 2 s428.val := bv s428
def s429 : { r : SegRes // r = rng 2 2157 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k429 : RBlkOk 2157 2 s429.val := bv s429
def s430 : { r : SegRes // r = rng 2 2159 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k430 : RBlkOk 2159 2 s430.val := bv s430
def s431 : { r : SegRes // r = rng 2 2161 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k431 : RBlkOk 2161 2 s431.val := bv s431
def bar_053 : PLift (RBlkOk 2147 2 s424.val ∧ RBlkOk 2149 2 s425.val ∧ RBlkOk 2151 2 s426.val ∧ RBlkOk 2153 2 s427.val ∧ RBlkOk 2155 2 s428.val ∧ RBlkOk 2157 2 s429.val ∧ RBlkOk 2159 2 s430.val ∧ RBlkOk 2161 2 s431.val) := ⟨⟨k424, k425, k426, k427, k428, k429, k430, k431⟩⟩
def s432 : { r : SegRes // r = rng 2 2163 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k432 : RBlkOk 2163 2 s432.val := bv s432
def s433 : { r : SegRes // r = rng 2 2165 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k433 : RBlkOk 2165 2 s433.val := bv s433
def s434 : { r : SegRes // r = rng 2 2167 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k434 : RBlkOk 2167 2 s434.val := bv s434
def s435 : { r : SegRes // r = rng 2 2169 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k435 : RBlkOk 2169 2 s435.val := bv s435
def s436 : { r : SegRes // r = rng 2 2171 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k436 : RBlkOk 2171 2 s436.val := bv s436
def s437 : { r : SegRes // r = rng 2 2173 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k437 : RBlkOk 2173 2 s437.val := bv s437
def s438 : { r : SegRes // r = rng 2 2175 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k438 : RBlkOk 2175 2 s438.val := bv s438
def s439 : { r : SegRes // r = rng 2 2177 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k439 : RBlkOk 2177 2 s439.val := bv s439
def bar_054 : PLift (RBlkOk 2163 2 s432.val ∧ RBlkOk 2165 2 s433.val ∧ RBlkOk 2167 2 s434.val ∧ RBlkOk 2169 2 s435.val ∧ RBlkOk 2171 2 s436.val ∧ RBlkOk 2173 2 s437.val ∧ RBlkOk 2175 2 s438.val ∧ RBlkOk 2177 2 s439.val) := ⟨⟨k432, k433, k434, k435, k436, k437, k438, k439⟩⟩
def s440 : { r : SegRes // r = rng 2 2179 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k440 : RBlkOk 2179 2 s440.val := bv s440
def s441 : { r : SegRes // r = rng 2 2181 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k441 : RBlkOk 2181 2 s441.val := bv s441
def s442 : { r : SegRes // r = rng 2 2183 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k442 : RBlkOk 2183 2 s442.val := bv s442
def s443 : { r : SegRes // r = rng 2 2185 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k443 : RBlkOk 2185 2 s443.val := bv s443
def s444 : { r : SegRes // r = rng 2 2187 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k444 : RBlkOk 2187 2 s444.val := bv s444
def s445 : { r : SegRes // r = rng 2 2189 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k445 : RBlkOk 2189 2 s445.val := bv s445
def s446 : { r : SegRes // r = rng 2 2191 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k446 : RBlkOk 2191 2 s446.val := bv s446
def s447 : { r : SegRes // r = rng 2 2193 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k447 : RBlkOk 2193 2 s447.val := bv s447
def bar_055 : PLift (RBlkOk 2179 2 s440.val ∧ RBlkOk 2181 2 s441.val ∧ RBlkOk 2183 2 s442.val ∧ RBlkOk 2185 2 s443.val ∧ RBlkOk 2187 2 s444.val ∧ RBlkOk 2189 2 s445.val ∧ RBlkOk 2191 2 s446.val ∧ RBlkOk 2193 2 s447.val) := ⟨⟨k440, k441, k442, k443, k444, k445, k446, k447⟩⟩
def s448 : { r : SegRes // r = rng 2 2195 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k448 : RBlkOk 2195 2 s448.val := bv s448
def s449 : { r : SegRes // r = rng 2 2197 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k449 : RBlkOk 2197 2 s449.val := bv s449
def s450 : { r : SegRes // r = rng 2 2199 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k450 : RBlkOk 2199 2 s450.val := bv s450
def s451 : { r : SegRes // r = rng 2 2201 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k451 : RBlkOk 2201 2 s451.val := bv s451
def s452 : { r : SegRes // r = rng 2 2203 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k452 : RBlkOk 2203 2 s452.val := bv s452
def s453 : { r : SegRes // r = rng 2 2205 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k453 : RBlkOk 2205 2 s453.val := bv s453
def s454 : { r : SegRes // r = rng 2 2207 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k454 : RBlkOk 2207 2 s454.val := bv s454
def s455 : { r : SegRes // r = rng 2 2209 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k455 : RBlkOk 2209 2 s455.val := bv s455
def bar_056 : PLift (RBlkOk 2195 2 s448.val ∧ RBlkOk 2197 2 s449.val ∧ RBlkOk 2199 2 s450.val ∧ RBlkOk 2201 2 s451.val ∧ RBlkOk 2203 2 s452.val ∧ RBlkOk 2205 2 s453.val ∧ RBlkOk 2207 2 s454.val ∧ RBlkOk 2209 2 s455.val) := ⟨⟨k448, k449, k450, k451, k452, k453, k454, k455⟩⟩
def s456 : { r : SegRes // r = rng 2 2211 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k456 : RBlkOk 2211 2 s456.val := bv s456
def s457 : { r : SegRes // r = rng 2 2213 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k457 : RBlkOk 2213 2 s457.val := bv s457
def s458 : { r : SegRes // r = rng 2 2215 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k458 : RBlkOk 2215 2 s458.val := bv s458
def s459 : { r : SegRes // r = rng 2 2217 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k459 : RBlkOk 2217 2 s459.val := bv s459
def s460 : { r : SegRes // r = rng 2 2219 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k460 : RBlkOk 2219 2 s460.val := bv s460
def s461 : { r : SegRes // r = rng 2 2221 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k461 : RBlkOk 2221 2 s461.val := bv s461
def s462 : { r : SegRes // r = rng 2 2223 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k462 : RBlkOk 2223 2 s462.val := bv s462
def s463 : { r : SegRes // r = rng 2 2225 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k463 : RBlkOk 2225 2 s463.val := bv s463
def bar_057 : PLift (RBlkOk 2211 2 s456.val ∧ RBlkOk 2213 2 s457.val ∧ RBlkOk 2215 2 s458.val ∧ RBlkOk 2217 2 s459.val ∧ RBlkOk 2219 2 s460.val ∧ RBlkOk 2221 2 s461.val ∧ RBlkOk 2223 2 s462.val ∧ RBlkOk 2225 2 s463.val) := ⟨⟨k456, k457, k458, k459, k460, k461, k462, k463⟩⟩
def s464 : { r : SegRes // r = rng 2 2227 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k464 : RBlkOk 2227 2 s464.val := bv s464
def s465 : { r : SegRes // r = rng 2 2229 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k465 : RBlkOk 2229 2 s465.val := bv s465
def s466 : { r : SegRes // r = rng 2 2231 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k466 : RBlkOk 2231 2 s466.val := bv s466
def s467 : { r : SegRes // r = rng 2 2233 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k467 : RBlkOk 2233 2 s467.val := bv s467
def s468 : { r : SegRes // r = rng 2 2235 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k468 : RBlkOk 2235 2 s468.val := bv s468
def s469 : { r : SegRes // r = rng 2 2237 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k469 : RBlkOk 2237 2 s469.val := bv s469
def s470 : { r : SegRes // r = rng 2 2239 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k470 : RBlkOk 2239 2 s470.val := bv s470
def s471 : { r : SegRes // r = rng 2 2241 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k471 : RBlkOk 2241 2 s471.val := bv s471
def bar_058 : PLift (RBlkOk 2227 2 s464.val ∧ RBlkOk 2229 2 s465.val ∧ RBlkOk 2231 2 s466.val ∧ RBlkOk 2233 2 s467.val ∧ RBlkOk 2235 2 s468.val ∧ RBlkOk 2237 2 s469.val ∧ RBlkOk 2239 2 s470.val ∧ RBlkOk 2241 2 s471.val) := ⟨⟨k464, k465, k466, k467, k468, k469, k470, k471⟩⟩
def s472 : { r : SegRes // r = rng 2 2243 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k472 : RBlkOk 2243 2 s472.val := bv s472
def s473 : { r : SegRes // r = rng 2 2245 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k473 : RBlkOk 2245 2 s473.val := bv s473
def s474 : { r : SegRes // r = rng 2 2247 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k474 : RBlkOk 2247 2 s474.val := bv s474
def s475 : { r : SegRes // r = rng 2 2249 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k475 : RBlkOk 2249 2 s475.val := bv s475
def s476 : { r : SegRes // r = rng 2 2251 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k476 : RBlkOk 2251 2 s476.val := bv s476
def s477 : { r : SegRes // r = rng 2 2253 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k477 : RBlkOk 2253 2 s477.val := bv s477
def s478 : { r : SegRes // r = rng 2 2255 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k478 : RBlkOk 2255 2 s478.val := bv s478
def s479 : { r : SegRes // r = rng 2 2257 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k479 : RBlkOk 2257 2 s479.val := bv s479
def bar_059 : PLift (RBlkOk 2243 2 s472.val ∧ RBlkOk 2245 2 s473.val ∧ RBlkOk 2247 2 s474.val ∧ RBlkOk 2249 2 s475.val ∧ RBlkOk 2251 2 s476.val ∧ RBlkOk 2253 2 s477.val ∧ RBlkOk 2255 2 s478.val ∧ RBlkOk 2257 2 s479.val) := ⟨⟨k472, k473, k474, k475, k476, k477, k478, k479⟩⟩
def s480 : { r : SegRes // r = rng 2 2259 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k480 : RBlkOk 2259 2 s480.val := bv s480
def s481 : { r : SegRes // r = rng 2 2261 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k481 : RBlkOk 2261 2 s481.val := bv s481
def s482 : { r : SegRes // r = rng 2 2263 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k482 : RBlkOk 2263 2 s482.val := bv s482
def s483 : { r : SegRes // r = rng 2 2265 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k483 : RBlkOk 2265 2 s483.val := bv s483
def s484 : { r : SegRes // r = rng 2 2267 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k484 : RBlkOk 2267 2 s484.val := bv s484
def s485 : { r : SegRes // r = rng 2 2269 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k485 : RBlkOk 2269 2 s485.val := bv s485
def s486 : { r : SegRes // r = rng 2 2271 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k486 : RBlkOk 2271 2 s486.val := bv s486
def s487 : { r : SegRes // r = rng 2 2273 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k487 : RBlkOk 2273 2 s487.val := bv s487
def bar_060 : PLift (RBlkOk 2259 2 s480.val ∧ RBlkOk 2261 2 s481.val ∧ RBlkOk 2263 2 s482.val ∧ RBlkOk 2265 2 s483.val ∧ RBlkOk 2267 2 s484.val ∧ RBlkOk 2269 2 s485.val ∧ RBlkOk 2271 2 s486.val ∧ RBlkOk 2273 2 s487.val) := ⟨⟨k480, k481, k482, k483, k484, k485, k486, k487⟩⟩
def s488 : { r : SegRes // r = rng 2 2275 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k488 : RBlkOk 2275 2 s488.val := bv s488
def s489 : { r : SegRes // r = rng 2 2277 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k489 : RBlkOk 2277 2 s489.val := bv s489
def s490 : { r : SegRes // r = rng 2 2279 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k490 : RBlkOk 2279 2 s490.val := bv s490
def s491 : { r : SegRes // r = rng 2 2281 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k491 : RBlkOk 2281 2 s491.val := bv s491
def s492 : { r : SegRes // r = rng 2 2283 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k492 : RBlkOk 2283 2 s492.val := bv s492
def s493 : { r : SegRes // r = rng 2 2285 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k493 : RBlkOk 2285 2 s493.val := bv s493
def s494 : { r : SegRes // r = rng 2 2287 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k494 : RBlkOk 2287 2 s494.val := bv s494
def s495 : { r : SegRes // r = rng 2 2289 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k495 : RBlkOk 2289 2 s495.val := bv s495
def bar_061 : PLift (RBlkOk 2275 2 s488.val ∧ RBlkOk 2277 2 s489.val ∧ RBlkOk 2279 2 s490.val ∧ RBlkOk 2281 2 s491.val ∧ RBlkOk 2283 2 s492.val ∧ RBlkOk 2285 2 s493.val ∧ RBlkOk 2287 2 s494.val ∧ RBlkOk 2289 2 s495.val) := ⟨⟨k488, k489, k490, k491, k492, k493, k494, k495⟩⟩
def s496 : { r : SegRes // r = rng 2 2291 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k496 : RBlkOk 2291 2 s496.val := bv s496
def s497 : { r : SegRes // r = rng 2 2293 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k497 : RBlkOk 2293 2 s497.val := bv s497
def s498 : { r : SegRes // r = rng 2 2295 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k498 : RBlkOk 2295 2 s498.val := bv s498
def s499 : { r : SegRes // r = rng 2 2297 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k499 : RBlkOk 2297 2 s499.val := bv s499
def s500 : { r : SegRes // r = rng 2 2299 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k500 : RBlkOk 2299 2 s500.val := bv s500
def s501 : { r : SegRes // r = rng 2 2301 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k501 : RBlkOk 2301 2 s501.val := bv s501
def s502 : { r : SegRes // r = rng 2 2303 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k502 : RBlkOk 2303 2 s502.val := bv s502
def s503 : { r : SegRes // r = rng 2 2305 2 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k503 : RBlkOk 2305 2 s503.val := bv s503
def bar_062 : PLift (RBlkOk 2291 2 s496.val ∧ RBlkOk 2293 2 s497.val ∧ RBlkOk 2295 2 s498.val ∧ RBlkOk 2297 2 s499.val ∧ RBlkOk 2299 2 s500.val ∧ RBlkOk 2301 2 s501.val ∧ RBlkOk 2303 2 s502.val ∧ RBlkOk 2305 2 s503.val) := ⟨⟨k496, k497, k498, k499, k500, k501, k502, k503⟩⟩
def s504 : { r : SegRes // r = rng 1 2307 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k504 : RBlkOk 2307 1 s504.val := bv s504
def s505 : { r : SegRes // r = rng 1 2308 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k505 : RBlkOk 2308 1 s505.val := bv s505
def s506 : { r : SegRes // r = rng 1 2309 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k506 : RBlkOk 2309 1 s506.val := bv s506
def s507 : { r : SegRes // r = rng 1 2310 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k507 : RBlkOk 2310 1 s507.val := bv s507
def s508 : { r : SegRes // r = rng 1 2311 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k508 : RBlkOk 2311 1 s508.val := bv s508
def s509 : { r : SegRes // r = rng 1 2312 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k509 : RBlkOk 2312 1 s509.val := bv s509
def s510 : { r : SegRes // r = rng 1 2313 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k510 : RBlkOk 2313 1 s510.val := bv s510
def s511 : { r : SegRes // r = rng 1 2314 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k511 : RBlkOk 2314 1 s511.val := bv s511
def bar_063 : PLift (RBlkOk 2307 1 s504.val ∧ RBlkOk 2308 1 s505.val ∧ RBlkOk 2309 1 s506.val ∧ RBlkOk 2310 1 s507.val ∧ RBlkOk 2311 1 s508.val ∧ RBlkOk 2312 1 s509.val ∧ RBlkOk 2313 1 s510.val ∧ RBlkOk 2314 1 s511.val) := ⟨⟨k504, k505, k506, k507, k508, k509, k510, k511⟩⟩
def s512 : { r : SegRes // r = rng 1 2315 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k512 : RBlkOk 2315 1 s512.val := bv s512
def s513 : { r : SegRes // r = rng 1 2316 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k513 : RBlkOk 2316 1 s513.val := bv s513
def s514 : { r : SegRes // r = rng 1 2317 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k514 : RBlkOk 2317 1 s514.val := bv s514
def s515 : { r : SegRes // r = rng 1 2318 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k515 : RBlkOk 2318 1 s515.val := bv s515
def s516 : { r : SegRes // r = rng 1 2319 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k516 : RBlkOk 2319 1 s516.val := bv s516
def s517 : { r : SegRes // r = rng 1 2320 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k517 : RBlkOk 2320 1 s517.val := bv s517
def s518 : { r : SegRes // r = rng 1 2321 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k518 : RBlkOk 2321 1 s518.val := bv s518
def s519 : { r : SegRes // r = rng 1 2322 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k519 : RBlkOk 2322 1 s519.val := bv s519
def bar_064 : PLift (RBlkOk 2315 1 s512.val ∧ RBlkOk 2316 1 s513.val ∧ RBlkOk 2317 1 s514.val ∧ RBlkOk 2318 1 s515.val ∧ RBlkOk 2319 1 s516.val ∧ RBlkOk 2320 1 s517.val ∧ RBlkOk 2321 1 s518.val ∧ RBlkOk 2322 1 s519.val) := ⟨⟨k512, k513, k514, k515, k516, k517, k518, k519⟩⟩
def s520 : { r : SegRes // r = rng 1 2323 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k520 : RBlkOk 2323 1 s520.val := bv s520
def s521 : { r : SegRes // r = rng 1 2324 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k521 : RBlkOk 2324 1 s521.val := bv s521
def s522 : { r : SegRes // r = rng 1 2325 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k522 : RBlkOk 2325 1 s522.val := bv s522
def s523 : { r : SegRes // r = rng 1 2326 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k523 : RBlkOk 2326 1 s523.val := bv s523
def s524 : { r : SegRes // r = rng 1 2327 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k524 : RBlkOk 2327 1 s524.val := bv s524
def s525 : { r : SegRes // r = rng 1 2328 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k525 : RBlkOk 2328 1 s525.val := bv s525
def s526 : { r : SegRes // r = rng 1 2329 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k526 : RBlkOk 2329 1 s526.val := bv s526
def s527 : { r : SegRes // r = rng 1 2330 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k527 : RBlkOk 2330 1 s527.val := bv s527
def bar_065 : PLift (RBlkOk 2323 1 s520.val ∧ RBlkOk 2324 1 s521.val ∧ RBlkOk 2325 1 s522.val ∧ RBlkOk 2326 1 s523.val ∧ RBlkOk 2327 1 s524.val ∧ RBlkOk 2328 1 s525.val ∧ RBlkOk 2329 1 s526.val ∧ RBlkOk 2330 1 s527.val) := ⟨⟨k520, k521, k522, k523, k524, k525, k526, k527⟩⟩
def s528 : { r : SegRes // r = rng 1 2331 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k528 : RBlkOk 2331 1 s528.val := bv s528
def s529 : { r : SegRes // r = rng 1 2332 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k529 : RBlkOk 2332 1 s529.val := bv s529
def s530 : { r : SegRes // r = rng 1 2333 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k530 : RBlkOk 2333 1 s530.val := bv s530
def s531 : { r : SegRes // r = rng 1 2334 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k531 : RBlkOk 2334 1 s531.val := bv s531
def s532 : { r : SegRes // r = rng 1 2335 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k532 : RBlkOk 2335 1 s532.val := bv s532
def s533 : { r : SegRes // r = rng 1 2336 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k533 : RBlkOk 2336 1 s533.val := bv s533
def s534 : { r : SegRes // r = rng 1 2337 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k534 : RBlkOk 2337 1 s534.val := bv s534
def s535 : { r : SegRes // r = rng 1 2338 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k535 : RBlkOk 2338 1 s535.val := bv s535
def bar_066 : PLift (RBlkOk 2331 1 s528.val ∧ RBlkOk 2332 1 s529.val ∧ RBlkOk 2333 1 s530.val ∧ RBlkOk 2334 1 s531.val ∧ RBlkOk 2335 1 s532.val ∧ RBlkOk 2336 1 s533.val ∧ RBlkOk 2337 1 s534.val ∧ RBlkOk 2338 1 s535.val) := ⟨⟨k528, k529, k530, k531, k532, k533, k534, k535⟩⟩
def s536 : { r : SegRes // r = rng 1 2339 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k536 : RBlkOk 2339 1 s536.val := bv s536
def s537 : { r : SegRes // r = rng 1 2340 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k537 : RBlkOk 2340 1 s537.val := bv s537
def s538 : { r : SegRes // r = rng 1 2341 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k538 : RBlkOk 2341 1 s538.val := bv s538
def s539 : { r : SegRes // r = rng 1 2342 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k539 : RBlkOk 2342 1 s539.val := bv s539
def s540 : { r : SegRes // r = rng 1 2343 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k540 : RBlkOk 2343 1 s540.val := bv s540
def s541 : { r : SegRes // r = rng 1 2344 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k541 : RBlkOk 2344 1 s541.val := bv s541
def s542 : { r : SegRes // r = rng 1 2345 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k542 : RBlkOk 2345 1 s542.val := bv s542
def s543 : { r : SegRes // r = rng 1 2346 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k543 : RBlkOk 2346 1 s543.val := bv s543
def bar_067 : PLift (RBlkOk 2339 1 s536.val ∧ RBlkOk 2340 1 s537.val ∧ RBlkOk 2341 1 s538.val ∧ RBlkOk 2342 1 s539.val ∧ RBlkOk 2343 1 s540.val ∧ RBlkOk 2344 1 s541.val ∧ RBlkOk 2345 1 s542.val ∧ RBlkOk 2346 1 s543.val) := ⟨⟨k536, k537, k538, k539, k540, k541, k542, k543⟩⟩
def s544 : { r : SegRes // r = rng 1 2347 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k544 : RBlkOk 2347 1 s544.val := bv s544
def s545 : { r : SegRes // r = rng 1 2348 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k545 : RBlkOk 2348 1 s545.val := bv s545
def s546 : { r : SegRes // r = rng 1 2349 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k546 : RBlkOk 2349 1 s546.val := bv s546
def s547 : { r : SegRes // r = rng 1 2350 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k547 : RBlkOk 2350 1 s547.val := bv s547
def s548 : { r : SegRes // r = rng 1 2351 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k548 : RBlkOk 2351 1 s548.val := bv s548
def s549 : { r : SegRes // r = rng 1 2352 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k549 : RBlkOk 2352 1 s549.val := bv s549
def s550 : { r : SegRes // r = rng 1 2353 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k550 : RBlkOk 2353 1 s550.val := bv s550
def s551 : { r : SegRes // r = rng 1 2354 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k551 : RBlkOk 2354 1 s551.val := bv s551
def bar_068 : PLift (RBlkOk 2347 1 s544.val ∧ RBlkOk 2348 1 s545.val ∧ RBlkOk 2349 1 s546.val ∧ RBlkOk 2350 1 s547.val ∧ RBlkOk 2351 1 s548.val ∧ RBlkOk 2352 1 s549.val ∧ RBlkOk 2353 1 s550.val ∧ RBlkOk 2354 1 s551.val) := ⟨⟨k544, k545, k546, k547, k548, k549, k550, k551⟩⟩
def s552 : { r : SegRes // r = rng 1 2355 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k552 : RBlkOk 2355 1 s552.val := bv s552
def s553 : { r : SegRes // r = rng 1 2356 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k553 : RBlkOk 2356 1 s553.val := bv s553
def s554 : { r : SegRes // r = rng 1 2357 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k554 : RBlkOk 2357 1 s554.val := bv s554
def s555 : { r : SegRes // r = rng 1 2358 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k555 : RBlkOk 2358 1 s555.val := bv s555
def s556 : { r : SegRes // r = rng 1 2359 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k556 : RBlkOk 2359 1 s556.val := bv s556
def s557 : { r : SegRes // r = rng 1 2360 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k557 : RBlkOk 2360 1 s557.val := bv s557
def s558 : { r : SegRes // r = rng 1 2361 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k558 : RBlkOk 2361 1 s558.val := bv s558
def s559 : { r : SegRes // r = rng 1 2362 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k559 : RBlkOk 2362 1 s559.val := bv s559
def bar_069 : PLift (RBlkOk 2355 1 s552.val ∧ RBlkOk 2356 1 s553.val ∧ RBlkOk 2357 1 s554.val ∧ RBlkOk 2358 1 s555.val ∧ RBlkOk 2359 1 s556.val ∧ RBlkOk 2360 1 s557.val ∧ RBlkOk 2361 1 s558.val ∧ RBlkOk 2362 1 s559.val) := ⟨⟨k552, k553, k554, k555, k556, k557, k558, k559⟩⟩
def s560 : { r : SegRes // r = rng 1 2363 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k560 : RBlkOk 2363 1 s560.val := bv s560
def s561 : { r : SegRes // r = rng 1 2364 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k561 : RBlkOk 2364 1 s561.val := bv s561
def s562 : { r : SegRes // r = rng 1 2365 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k562 : RBlkOk 2365 1 s562.val := bv s562
def s563 : { r : SegRes // r = rng 1 2366 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k563 : RBlkOk 2366 1 s563.val := bv s563
def s564 : { r : SegRes // r = rng 1 2367 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k564 : RBlkOk 2367 1 s564.val := bv s564
def s565 : { r : SegRes // r = rng 1 2368 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k565 : RBlkOk 2368 1 s565.val := bv s565
def s566 : { r : SegRes // r = rng 1 2369 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k566 : RBlkOk 2369 1 s566.val := bv s566
def s567 : { r : SegRes // r = rng 1 2370 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k567 : RBlkOk 2370 1 s567.val := bv s567
def bar_070 : PLift (RBlkOk 2363 1 s560.val ∧ RBlkOk 2364 1 s561.val ∧ RBlkOk 2365 1 s562.val ∧ RBlkOk 2366 1 s563.val ∧ RBlkOk 2367 1 s564.val ∧ RBlkOk 2368 1 s565.val ∧ RBlkOk 2369 1 s566.val ∧ RBlkOk 2370 1 s567.val) := ⟨⟨k560, k561, k562, k563, k564, k565, k566, k567⟩⟩
def s568 : { r : SegRes // r = rng 1 2371 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k568 : RBlkOk 2371 1 s568.val := bv s568
def s569 : { r : SegRes // r = rng 1 2372 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k569 : RBlkOk 2372 1 s569.val := bv s569
def s570 : { r : SegRes // r = rng 1 2373 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k570 : RBlkOk 2373 1 s570.val := bv s570
def s571 : { r : SegRes // r = rng 1 2374 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k571 : RBlkOk 2374 1 s571.val := bv s571
def s572 : { r : SegRes // r = rng 1 2375 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k572 : RBlkOk 2375 1 s572.val := bv s572
def s573 : { r : SegRes // r = rng 1 2376 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k573 : RBlkOk 2376 1 s573.val := bv s573
def s574 : { r : SegRes // r = rng 1 2377 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k574 : RBlkOk 2377 1 s574.val := bv s574
def s575 : { r : SegRes // r = rng 1 2378 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k575 : RBlkOk 2378 1 s575.val := bv s575
def bar_071 : PLift (RBlkOk 2371 1 s568.val ∧ RBlkOk 2372 1 s569.val ∧ RBlkOk 2373 1 s570.val ∧ RBlkOk 2374 1 s571.val ∧ RBlkOk 2375 1 s572.val ∧ RBlkOk 2376 1 s573.val ∧ RBlkOk 2377 1 s574.val ∧ RBlkOk 2378 1 s575.val) := ⟨⟨k568, k569, k570, k571, k572, k573, k574, k575⟩⟩
def s576 : { r : SegRes // r = rng 1 2379 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k576 : RBlkOk 2379 1 s576.val := bv s576
def s577 : { r : SegRes // r = rng 1 2380 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k577 : RBlkOk 2380 1 s577.val := bv s577
def s578 : { r : SegRes // r = rng 1 2381 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k578 : RBlkOk 2381 1 s578.val := bv s578
def s579 : { r : SegRes // r = rng 1 2382 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k579 : RBlkOk 2382 1 s579.val := bv s579
def s580 : { r : SegRes // r = rng 1 2383 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k580 : RBlkOk 2383 1 s580.val := bv s580
def s581 : { r : SegRes // r = rng 1 2384 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k581 : RBlkOk 2384 1 s581.val := bv s581
def s582 : { r : SegRes // r = rng 1 2385 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k582 : RBlkOk 2385 1 s582.val := bv s582
def s583 : { r : SegRes // r = rng 1 2386 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k583 : RBlkOk 2386 1 s583.val := bv s583
def bar_072 : PLift (RBlkOk 2379 1 s576.val ∧ RBlkOk 2380 1 s577.val ∧ RBlkOk 2381 1 s578.val ∧ RBlkOk 2382 1 s579.val ∧ RBlkOk 2383 1 s580.val ∧ RBlkOk 2384 1 s581.val ∧ RBlkOk 2385 1 s582.val ∧ RBlkOk 2386 1 s583.val) := ⟨⟨k576, k577, k578, k579, k580, k581, k582, k583⟩⟩
def s584 : { r : SegRes // r = rng 1 2387 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k584 : RBlkOk 2387 1 s584.val := bv s584
def s585 : { r : SegRes // r = rng 1 2388 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k585 : RBlkOk 2388 1 s585.val := bv s585
def s586 : { r : SegRes // r = rng 1 2389 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k586 : RBlkOk 2389 1 s586.val := bv s586
def s587 : { r : SegRes // r = rng 1 2390 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k587 : RBlkOk 2390 1 s587.val := bv s587
def s588 : { r : SegRes // r = rng 1 2391 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k588 : RBlkOk 2391 1 s588.val := bv s588
def s589 : { r : SegRes // r = rng 1 2392 1 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k589 : RBlkOk 2392 1 s589.val := bv s589
def s590 : { r : SegRes // r = rng 4 2393 7 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k590 : RBlkOk 2393 7 s590.val := bv s590
def bar_073 : PLift (RBlkOk 2387 1 s584.val ∧ RBlkOk 2388 1 s585.val ∧ RBlkOk 2389 1 s586.val ∧ RBlkOk 2390 1 s587.val ∧ RBlkOk 2391 1 s588.val ∧ RBlkOk 2392 1 s589.val ∧ RBlkOk 2393 7 s590.val) := ⟨⟨k584, k585, k586, k587, k588, k589, k590⟩⟩
def seg0_raw : SegRes := mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s0.val) (mergeSeg (s1.val) (s2.val) 8) 8) (mergeSeg (s3.val) (mergeSeg (s4.val) (s5.val) 8) 8) 24) (mergeSeg (mergeSeg (s6.val) (mergeSeg (s7.val) (s8.val) 8) 8) (mergeSeg (s9.val) (mergeSeg (s10.val) (s11.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s12.val) (mergeSeg (s13.val) (s14.val) 8) 8) (mergeSeg (s15.val) (mergeSeg (s16.val) (s17.val) 8) 8) 24) (mergeSeg (mergeSeg (s18.val) (mergeSeg (s19.val) (s20.val) 8) 8) (mergeSeg (mergeSeg (s21.val) (s22.val) 8) (mergeSeg (s23.val) (s24.val) 8) 16) 24) 48) 96) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s25.val) (mergeSeg (s26.val) (s27.val) 8) 8) (mergeSeg (s28.val) (mergeSeg (s29.val) (s30.val) 8) 8) 24) (mergeSeg (mergeSeg (s31.val) (mergeSeg (s32.val) (s33.val) 8) 8) (mergeSeg (s34.val) (mergeSeg (s35.val) (s36.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s37.val) (mergeSeg (s38.val) (s39.val) 8) 8) (mergeSeg (s40.val) (mergeSeg (s41.val) (s42.val) 8) 8) 24) (mergeSeg (mergeSeg (s43.val) (mergeSeg (s44.val) (s45.val) 8) 8) (mergeSeg (mergeSeg (s46.val) (s47.val) 8) (mergeSeg (s48.val) (s49.val) 8) 16) 24) 48) 96) 200) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s50.val) (mergeSeg (s51.val) (s52.val) 8) 8) (mergeSeg (s53.val) (mergeSeg (s54.val) (s55.val) 8) 8) 24) (mergeSeg (mergeSeg (s56.val) (mergeSeg (s57.val) (s58.val) 8) 8) (mergeSeg (s59.val) (mergeSeg (s60.val) (s61.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s62.val) (mergeSeg (s63.val) (s64.val) 8) 8) (mergeSeg (s65.val) (mergeSeg (s66.val) (s67.val) 8) 8) 24) (mergeSeg (mergeSeg (s68.val) (mergeSeg (s69.val) (s70.val) 8) 8) (mergeSeg (mergeSeg (s71.val) (s72.val) 8) (mergeSeg (s73.val) (s74.val) 8) 16) 24) 48) 96) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s75.val) (mergeSeg (s76.val) (s77.val) 8) 8) (mergeSeg (s78.val) (mergeSeg (s79.val) (s80.val) 8) 8) 24) (mergeSeg (mergeSeg (s81.val) (mergeSeg (s82.val) (s83.val) 8) 8) (mergeSeg (s84.val) (mergeSeg (s85.val) (s86.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s87.val) (mergeSeg (s88.val) (s89.val) 8) 8) (mergeSeg (s90.val) (mergeSeg (s91.val) (s92.val) 8) 8) 24) (mergeSeg (mergeSeg (s93.val) (mergeSeg (s94.val) (s95.val) 8) 8) (mergeSeg (mergeSeg (s96.val) (s97.val) 8) (mergeSeg (s98.val) (s99.val) 8) 16) 24) 48) 96) 200) 400
theorem seg0_raw_ok : RBlkOk 0 800 seg0_raw := m2 800 (m2 400 (m2 200 (m2 96 (m2 48 (m2 24 (k0) (m2 16 (k1) (k2))) (m2 24 (k3) (m2 16 (k4) (k5)))) (m2 48 (m2 24 (k6) (m2 16 (k7) (k8))) (m2 24 (k9) (m2 16 (k10) (k11))))) (m2 104 (m2 48 (m2 24 (k12) (m2 16 (k13) (k14))) (m2 24 (k15) (m2 16 (k16) (k17)))) (m2 56 (m2 24 (k18) (m2 16 (k19) (k20))) (m2 32 (m2 16 (k21) (k22)) (m2 16 (k23) (k24)))))) (m2 200 (m2 96 (m2 48 (m2 24 (k25) (m2 16 (k26) (k27))) (m2 24 (k28) (m2 16 (k29) (k30)))) (m2 48 (m2 24 (k31) (m2 16 (k32) (k33))) (m2 24 (k34) (m2 16 (k35) (k36))))) (m2 104 (m2 48 (m2 24 (k37) (m2 16 (k38) (k39))) (m2 24 (k40) (m2 16 (k41) (k42)))) (m2 56 (m2 24 (k43) (m2 16 (k44) (k45))) (m2 32 (m2 16 (k46) (k47)) (m2 16 (k48) (k49))))))) (m2 400 (m2 200 (m2 96 (m2 48 (m2 24 (k50) (m2 16 (k51) (k52))) (m2 24 (k53) (m2 16 (k54) (k55)))) (m2 48 (m2 24 (k56) (m2 16 (k57) (k58))) (m2 24 (k59) (m2 16 (k60) (k61))))) (m2 104 (m2 48 (m2 24 (k62) (m2 16 (k63) (k64))) (m2 24 (k65) (m2 16 (k66) (k67)))) (m2 56 (m2 24 (k68) (m2 16 (k69) (k70))) (m2 32 (m2 16 (k71) (k72)) (m2 16 (k73) (k74)))))) (m2 200 (m2 96 (m2 48 (m2 24 (k75) (m2 16 (k76) (k77))) (m2 24 (k78) (m2 16 (k79) (k80)))) (m2 48 (m2 24 (k81) (m2 16 (k82) (k83))) (m2 24 (k84) (m2 16 (k85) (k86))))) (m2 104 (m2 48 (m2 24 (k87) (m2 16 (k88) (k89))) (m2 24 (k90) (m2 16 (k91) (k92)))) (m2 56 (m2 24 (k93) (m2 16 (k94) (k95))) (m2 32 (m2 16 (k96) (k97)) (m2 16 (k98) (k99)))))))
def seg1_raw : SegRes := mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s100.val) (mergeSeg (s101.val) (s102.val) 8) 8) (mergeSeg (s103.val) (mergeSeg (s104.val) (s105.val) 8) 8) 24) (mergeSeg (mergeSeg (s106.val) (mergeSeg (s107.val) (s108.val) 8) 8) (mergeSeg (s109.val) (mergeSeg (s110.val) (s111.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s112.val) (mergeSeg (s113.val) (s114.val) 8) 8) (mergeSeg (s115.val) (mergeSeg (s116.val) (s117.val) 8) 8) 24) (mergeSeg (mergeSeg (s118.val) (mergeSeg (s119.val) (s120.val) 8) 8) (mergeSeg (mergeSeg (s121.val) (s122.val) 8) (mergeSeg (s123.val) (s124.val) 8) 16) 24) 48) 96) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s125.val) (mergeSeg (s126.val) (s127.val) 8) 8) (mergeSeg (s128.val) (mergeSeg (s129.val) (s130.val) 8) 8) 24) (mergeSeg (mergeSeg (s131.val) (mergeSeg (s132.val) (s133.val) 8) 8) (mergeSeg (s134.val) (mergeSeg (s135.val) (s136.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s137.val) (mergeSeg (s138.val) (s139.val) 8) 8) (mergeSeg (s140.val) (mergeSeg (s141.val) (s142.val) 8) 8) 24) (mergeSeg (mergeSeg (s143.val) (mergeSeg (s144.val) (s145.val) 8) 8) (mergeSeg (mergeSeg (s146.val) (s147.val) 8) (mergeSeg (s148.val) (s149.val) 8) 16) 24) 48) 96) 200) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s150.val) (mergeSeg (s151.val) (s152.val) 8) 8) (mergeSeg (s153.val) (mergeSeg (s154.val) (s155.val) 8) 8) 24) (mergeSeg (mergeSeg (s156.val) (mergeSeg (s157.val) (s158.val) 8) 8) (mergeSeg (s159.val) (mergeSeg (s160.val) (s161.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s162.val) (mergeSeg (s163.val) (s164.val) 8) 8) (mergeSeg (s165.val) (mergeSeg (s166.val) (s167.val) 8) 8) 24) (mergeSeg (mergeSeg (s168.val) (mergeSeg (s169.val) (s170.val) 8) 8) (mergeSeg (mergeSeg (s171.val) (s172.val) 8) (mergeSeg (s173.val) (s174.val) 8) 16) 24) 48) 96) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s175.val) (mergeSeg (s176.val) (s177.val) 8) 8) (mergeSeg (s178.val) (mergeSeg (s179.val) (s180.val) 8) 8) 24) (mergeSeg (mergeSeg (s181.val) (mergeSeg (s182.val) (s183.val) 8) 8) (mergeSeg (s184.val) (mergeSeg (s185.val) (s186.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s187.val) (mergeSeg (s188.val) (s189.val) 8) 8) (mergeSeg (s190.val) (mergeSeg (s191.val) (s192.val) 8) 8) 24) (mergeSeg (mergeSeg (s193.val) (mergeSeg (s194.val) (s195.val) 8) 8) (mergeSeg (mergeSeg (s196.val) (s197.val) 8) (mergeSeg (s198.val) (s199.val) 8) 16) 24) 48) 96) 200) 400
theorem seg1_raw_ok : RBlkOk 800 800 seg1_raw := m2 800 (m2 400 (m2 200 (m2 96 (m2 48 (m2 24 (k100) (m2 16 (k101) (k102))) (m2 24 (k103) (m2 16 (k104) (k105)))) (m2 48 (m2 24 (k106) (m2 16 (k107) (k108))) (m2 24 (k109) (m2 16 (k110) (k111))))) (m2 104 (m2 48 (m2 24 (k112) (m2 16 (k113) (k114))) (m2 24 (k115) (m2 16 (k116) (k117)))) (m2 56 (m2 24 (k118) (m2 16 (k119) (k120))) (m2 32 (m2 16 (k121) (k122)) (m2 16 (k123) (k124)))))) (m2 200 (m2 96 (m2 48 (m2 24 (k125) (m2 16 (k126) (k127))) (m2 24 (k128) (m2 16 (k129) (k130)))) (m2 48 (m2 24 (k131) (m2 16 (k132) (k133))) (m2 24 (k134) (m2 16 (k135) (k136))))) (m2 104 (m2 48 (m2 24 (k137) (m2 16 (k138) (k139))) (m2 24 (k140) (m2 16 (k141) (k142)))) (m2 56 (m2 24 (k143) (m2 16 (k144) (k145))) (m2 32 (m2 16 (k146) (k147)) (m2 16 (k148) (k149))))))) (m2 400 (m2 200 (m2 96 (m2 48 (m2 24 (k150) (m2 16 (k151) (k152))) (m2 24 (k153) (m2 16 (k154) (k155)))) (m2 48 (m2 24 (k156) (m2 16 (k157) (k158))) (m2 24 (k159) (m2 16 (k160) (k161))))) (m2 104 (m2 48 (m2 24 (k162) (m2 16 (k163) (k164))) (m2 24 (k165) (m2 16 (k166) (k167)))) (m2 56 (m2 24 (k168) (m2 16 (k169) (k170))) (m2 32 (m2 16 (k171) (k172)) (m2 16 (k173) (k174)))))) (m2 200 (m2 96 (m2 48 (m2 24 (k175) (m2 16 (k176) (k177))) (m2 24 (k178) (m2 16 (k179) (k180)))) (m2 48 (m2 24 (k181) (m2 16 (k182) (k183))) (m2 24 (k184) (m2 16 (k185) (k186))))) (m2 104 (m2 48 (m2 24 (k187) (m2 16 (k188) (k189))) (m2 24 (k190) (m2 16 (k191) (k192)))) (m2 56 (m2 24 (k193) (m2 16 (k194) (k195))) (m2 32 (m2 16 (k196) (k197)) (m2 16 (k198) (k199)))))))
def seg2_raw : SegRes := mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s200.val) (mergeSeg (s201.val) (s202.val) 8) 8) (mergeSeg (s203.val) (mergeSeg (s204.val) (s205.val) 8) 8) 24) (mergeSeg (mergeSeg (s206.val) (mergeSeg (s207.val) (s208.val) 8) 8) (mergeSeg (s209.val) (mergeSeg (s210.val) (s211.val) 8) 8) 24) 48) (mergeSeg (mergeSeg (mergeSeg (s212.val) (mergeSeg (s213.val) (s214.val) 8) 8) (mergeSeg (s215.val) (mergeSeg (s216.val) (s217.val) 5) 8) 24) (mergeSeg (mergeSeg (s218.val) (mergeSeg (s219.val) (s220.val) 2) 2) (mergeSeg (s221.val) (mergeSeg (s222.val) (s223.val) 2) 2) 6) 39) 96) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s224.val) (mergeSeg (s225.val) (s226.val) 2) 2) (mergeSeg (s227.val) (mergeSeg (s228.val) (s229.val) 2) 2) 6) (mergeSeg (mergeSeg (s230.val) (mergeSeg (s231.val) (s232.val) 2) 2) (mergeSeg (s233.val) (mergeSeg (s234.val) (s235.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s236.val) (mergeSeg (s237.val) (s238.val) 2) 2) (mergeSeg (s239.val) (mergeSeg (s240.val) (s241.val) 2) 2) 6) (mergeSeg (mergeSeg (s242.val) (mergeSeg (s243.val) (s244.val) 2) 2) (mergeSeg (s245.val) (mergeSeg (s246.val) (s247.val) 2) 2) 6) 12) 24) 147) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s248.val) (mergeSeg (s249.val) (s250.val) 2) 2) (mergeSeg (s251.val) (mergeSeg (s252.val) (s253.val) 2) 2) 6) (mergeSeg (mergeSeg (s254.val) (mergeSeg (s255.val) (s256.val) 2) 2) (mergeSeg (s257.val) (mergeSeg (s258.val) (s259.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s260.val) (mergeSeg (s261.val) (s262.val) 2) 2) (mergeSeg (s263.val) (mergeSeg (s264.val) (s265.val) 2) 2) 6) (mergeSeg (mergeSeg (s266.val) (mergeSeg (s267.val) (s268.val) 2) 2) (mergeSeg (s269.val) (mergeSeg (s270.val) (s271.val) 2) 2) 6) 12) 24) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s272.val) (mergeSeg (s273.val) (s274.val) 2) 2) (mergeSeg (s275.val) (mergeSeg (s276.val) (s277.val) 2) 2) 6) (mergeSeg (mergeSeg (s278.val) (mergeSeg (s279.val) (s280.val) 2) 2) (mergeSeg (s281.val) (mergeSeg (s282.val) (s283.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s284.val) (mergeSeg (s285.val) (s286.val) 2) 2) (mergeSeg (s287.val) (mergeSeg (s288.val) (s289.val) 2) 2) 6) (mergeSeg (mergeSeg (s290.val) (mergeSeg (s291.val) (s292.val) 2) 2) (mergeSeg (mergeSeg (s293.val) (s294.val) 2) (mergeSeg (s295.val) (s296.val) 2) 4) 6) 12) 24) 48) 195) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s297.val) (mergeSeg (s298.val) (s299.val) 2) 2) (mergeSeg (s300.val) (mergeSeg (s301.val) (s302.val) 2) 2) 6) (mergeSeg (mergeSeg (s303.val) (mergeSeg (s304.val) (s305.val) 2) 2) (mergeSeg (s306.val) (mergeSeg (s307.val) (s308.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s309.val) (mergeSeg (s310.val) (s311.val) 2) 2) (mergeSeg (s312.val) (mergeSeg (s313.val) (s314.val) 2) 2) 6) (mergeSeg (mergeSeg (s315.val) (mergeSeg (s316.val) (s317.val) 2) 2) (mergeSeg (s318.val) (mergeSeg (s319.val) (s320.val) 2) 2) 6) 12) 24) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s321.val) (mergeSeg (s322.val) (s323.val) 2) 2) (mergeSeg (s324.val) (mergeSeg (s325.val) (s326.val) 2) 2) 6) (mergeSeg (mergeSeg (s327.val) (mergeSeg (s328.val) (s329.val) 2) 2) (mergeSeg (s330.val) (mergeSeg (s331.val) (s332.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s333.val) (mergeSeg (s334.val) (s335.val) 2) 2) (mergeSeg (s336.val) (mergeSeg (s337.val) (s338.val) 2) 2) 6) (mergeSeg (mergeSeg (s339.val) (mergeSeg (s340.val) (s341.val) 2) 2) (mergeSeg (mergeSeg (s342.val) (s343.val) 2) (mergeSeg (s344.val) (s345.val) 2) 4) 6) 12) 24) 48) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s346.val) (mergeSeg (s347.val) (s348.val) 2) 2) (mergeSeg (s349.val) (mergeSeg (s350.val) (s351.val) 2) 2) 6) (mergeSeg (mergeSeg (s352.val) (mergeSeg (s353.val) (s354.val) 2) 2) (mergeSeg (s355.val) (mergeSeg (s356.val) (s357.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s358.val) (mergeSeg (s359.val) (s360.val) 2) 2) (mergeSeg (s361.val) (mergeSeg (s362.val) (s363.val) 2) 2) 6) (mergeSeg (mergeSeg (s364.val) (mergeSeg (s365.val) (s366.val) 2) 2) (mergeSeg (s367.val) (mergeSeg (s368.val) (s369.val) 2) 2) 6) 12) 24) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s370.val) (mergeSeg (s371.val) (s372.val) 2) 2) (mergeSeg (s373.val) (mergeSeg (s374.val) (s375.val) 2) 2) 6) (mergeSeg (mergeSeg (s376.val) (mergeSeg (s377.val) (s378.val) 2) 2) (mergeSeg (s379.val) (mergeSeg (s380.val) (s381.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s382.val) (mergeSeg (s383.val) (s384.val) 2) 2) (mergeSeg (s385.val) (mergeSeg (s386.val) (s387.val) 2) 2) 6) (mergeSeg (mergeSeg (s388.val) (mergeSeg (s389.val) (s390.val) 2) 2) (mergeSeg (mergeSeg (s391.val) (s392.val) 2) (mergeSeg (s393.val) (s394.val) 2) 4) 6) 12) 24) 48) 98) 293) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s395.val) (mergeSeg (s396.val) (s397.val) 2) 2) (mergeSeg (s398.val) (mergeSeg (s399.val) (s400.val) 2) 2) 6) (mergeSeg (mergeSeg (s401.val) (mergeSeg (s402.val) (s403.val) 2) 2) (mergeSeg (s404.val) (mergeSeg (s405.val) (s406.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s407.val) (mergeSeg (s408.val) (s409.val) 2) 2) (mergeSeg (s410.val) (mergeSeg (s411.val) (s412.val) 2) 2) 6) (mergeSeg (mergeSeg (s413.val) (mergeSeg (s414.val) (s415.val) 2) 2) (mergeSeg (s416.val) (mergeSeg (s417.val) (s418.val) 2) 2) 6) 12) 24) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s419.val) (mergeSeg (s420.val) (s421.val) 2) 2) (mergeSeg (s422.val) (mergeSeg (s423.val) (s424.val) 2) 2) 6) (mergeSeg (mergeSeg (s425.val) (mergeSeg (s426.val) (s427.val) 2) 2) (mergeSeg (s428.val) (mergeSeg (s429.val) (s430.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s431.val) (mergeSeg (s432.val) (s433.val) 2) 2) (mergeSeg (s434.val) (mergeSeg (s435.val) (s436.val) 2) 2) 6) (mergeSeg (mergeSeg (s437.val) (mergeSeg (s438.val) (s439.val) 2) 2) (mergeSeg (mergeSeg (s440.val) (s441.val) 2) (mergeSeg (s442.val) (s443.val) 2) 4) 6) 12) 24) 48) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s444.val) (mergeSeg (s445.val) (s446.val) 2) 2) (mergeSeg (s447.val) (mergeSeg (s448.val) (s449.val) 2) 2) 6) (mergeSeg (mergeSeg (s450.val) (mergeSeg (s451.val) (s452.val) 2) 2) (mergeSeg (s453.val) (mergeSeg (s454.val) (s455.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s456.val) (mergeSeg (s457.val) (s458.val) 2) 2) (mergeSeg (s459.val) (mergeSeg (s460.val) (s461.val) 2) 2) 6) (mergeSeg (mergeSeg (s462.val) (mergeSeg (s463.val) (s464.val) 2) 2) (mergeSeg (s465.val) (mergeSeg (s466.val) (s467.val) 2) 2) 6) 12) 24) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s468.val) (mergeSeg (s469.val) (s470.val) 2) 2) (mergeSeg (s471.val) (mergeSeg (s472.val) (s473.val) 2) 2) 6) (mergeSeg (mergeSeg (s474.val) (mergeSeg (s475.val) (s476.val) 2) 2) (mergeSeg (s477.val) (mergeSeg (s478.val) (s479.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s480.val) (mergeSeg (s481.val) (s482.val) 2) 2) (mergeSeg (s483.val) (mergeSeg (s484.val) (s485.val) 2) 2) 6) (mergeSeg (mergeSeg (s486.val) (mergeSeg (s487.val) (s488.val) 2) 2) (mergeSeg (mergeSeg (s489.val) (s490.val) 2) (mergeSeg (s491.val) (s492.val) 2) 4) 6) 12) 24) 48) 98) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s493.val) (mergeSeg (s494.val) (s495.val) 2) 2) (mergeSeg (s496.val) (mergeSeg (s497.val) (s498.val) 2) 2) 6) (mergeSeg (mergeSeg (s499.val) (mergeSeg (s500.val) (s501.val) 2) 2) (mergeSeg (s502.val) (mergeSeg (s503.val) (s504.val) 2) 2) 6) 12) (mergeSeg (mergeSeg (mergeSeg (s505.val) (mergeSeg (s506.val) (s507.val) 1) 1) (mergeSeg (s508.val) (mergeSeg (s509.val) (s510.val) 1) 1) 3) (mergeSeg (mergeSeg (s511.val) (mergeSeg (s512.val) (s513.val) 1) 1) (mergeSeg (s514.val) (mergeSeg (s515.val) (s516.val) 1) 1) 3) 6) 23) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s517.val) (mergeSeg (s518.val) (s519.val) 1) 1) (mergeSeg (s520.val) (mergeSeg (s521.val) (s522.val) 1) 1) 3) (mergeSeg (mergeSeg (s523.val) (mergeSeg (s524.val) (s525.val) 1) 1) (mergeSeg (s526.val) (mergeSeg (s527.val) (s528.val) 1) 1) 3) 6) (mergeSeg (mergeSeg (mergeSeg (s529.val) (mergeSeg (s530.val) (s531.val) 1) 1) (mergeSeg (s532.val) (mergeSeg (s533.val) (s534.val) 1) 1) 3) (mergeSeg (mergeSeg (s535.val) (mergeSeg (s536.val) (s537.val) 1) 1) (mergeSeg (mergeSeg (s538.val) (s539.val) 1) (mergeSeg (s540.val) (s541.val) 1) 2) 3) 6) 12) 35) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s542.val) (mergeSeg (s543.val) (s544.val) 1) 1) (mergeSeg (s545.val) (mergeSeg (s546.val) (s547.val) 1) 1) 3) (mergeSeg (mergeSeg (s548.val) (mergeSeg (s549.val) (s550.val) 1) 1) (mergeSeg (s551.val) (mergeSeg (s552.val) (s553.val) 1) 1) 3) 6) (mergeSeg (mergeSeg (mergeSeg (s554.val) (mergeSeg (s555.val) (s556.val) 1) 1) (mergeSeg (s557.val) (mergeSeg (s558.val) (s559.val) 1) 1) 3) (mergeSeg (mergeSeg (s560.val) (mergeSeg (s561.val) (s562.val) 1) 1) (mergeSeg (s563.val) (mergeSeg (s564.val) (s565.val) 1) 1) 3) 6) 12) (mergeSeg (mergeSeg (mergeSeg (mergeSeg (s566.val) (mergeSeg (s567.val) (s568.val) 1) 1) (mergeSeg (s569.val) (mergeSeg (s570.val) (s571.val) 1) 1) 3) (mergeSeg (mergeSeg (s572.val) (mergeSeg (s573.val) (s574.val) 1) 1) (mergeSeg (s575.val) (mergeSeg (s576.val) (s577.val) 1) 1) 3) 6) (mergeSeg (mergeSeg (mergeSeg (s578.val) (mergeSeg (s579.val) (s580.val) 1) 1) (mergeSeg (s581.val) (mergeSeg (s582.val) (s583.val) 1) 1) 3) (mergeSeg (mergeSeg (s584.val) (mergeSeg (s585.val) (s586.val) 1) 1) (mergeSeg (mergeSeg (s587.val) (s588.val) 1) (mergeSeg (s589.val) (s590.val) 1) 2) 3) 6) 12) 24) 60) 196) 489
theorem seg2_raw_ok : RBlkOk 1600 800 seg2_raw := m2 800 (m2 489 (m2 293 (m2 195 (m2 147 (m2 96 (m2 48 (m2 24 (k200) (m2 16 (k201) (k202))) (m2 24 (k203) (m2 16 (k204) (k205)))) (m2 48 (m2 24 (k206) (m2 16 (k207) (k208))) (m2 24 (k209) (m2 16 (k210) (k211))))) (m2 51 (m2 39 (m2 24 (k212) (m2 16 (k213) (k214))) (m2 15 (k215) (m2 7 (k216) (k217)))) (m2 12 (m2 6 (k218) (m2 4 (k219) (k220))) (m2 6 (k221) (m2 4 (k222) (k223)))))) (m2 48 (m2 24 (m2 12 (m2 6 (k224) (m2 4 (k225) (k226))) (m2 6 (k227) (m2 4 (k228) (k229)))) (m2 12 (m2 6 (k230) (m2 4 (k231) (k232))) (m2 6 (k233) (m2 4 (k234) (k235))))) (m2 24 (m2 12 (m2 6 (k236) (m2 4 (k237) (k238))) (m2 6 (k239) (m2 4 (k240) (k241)))) (m2 12 (m2 6 (k242) (m2 4 (k243) (k244))) (m2 6 (k245) (m2 4 (k246) (k247))))))) (m2 98 (m2 48 (m2 24 (m2 12 (m2 6 (k248) (m2 4 (k249) (k250))) (m2 6 (k251) (m2 4 (k252) (k253)))) (m2 12 (m2 6 (k254) (m2 4 (k255) (k256))) (m2 6 (k257) (m2 4 (k258) (k259))))) (m2 24 (m2 12 (m2 6 (k260) (m2 4 (k261) (k262))) (m2 6 (k263) (m2 4 (k264) (k265)))) (m2 12 (m2 6 (k266) (m2 4 (k267) (k268))) (m2 6 (k269) (m2 4 (k270) (k271)))))) (m2 50 (m2 24 (m2 12 (m2 6 (k272) (m2 4 (k273) (k274))) (m2 6 (k275) (m2 4 (k276) (k277)))) (m2 12 (m2 6 (k278) (m2 4 (k279) (k280))) (m2 6 (k281) (m2 4 (k282) (k283))))) (m2 26 (m2 12 (m2 6 (k284) (m2 4 (k285) (k286))) (m2 6 (k287) (m2 4 (k288) (k289)))) (m2 14 (m2 6 (k290) (m2 4 (k291) (k292))) (m2 8 (m2 4 (k293) (k294)) (m2 4 (k295) (k296)))))))) (m2 196 (m2 98 (m2 48 (m2 24 (m2 12 (m2 6 (k297) (m2 4 (k298) (k299))) (m2 6 (k300) (m2 4 (k301) (k302)))) (m2 12 (m2 6 (k303) (m2 4 (k304) (k305))) (m2 6 (k306) (m2 4 (k307) (k308))))) (m2 24 (m2 12 (m2 6 (k309) (m2 4 (k310) (k311))) (m2 6 (k312) (m2 4 (k313) (k314)))) (m2 12 (m2 6 (k315) (m2 4 (k316) (k317))) (m2 6 (k318) (m2 4 (k319) (k320)))))) (m2 50 (m2 24 (m2 12 (m2 6 (k321) (m2 4 (k322) (k323))) (m2 6 (k324) (m2 4 (k325) (k326)))) (m2 12 (m2 6 (k327) (m2 4 (k328) (k329))) (m2 6 (k330) (m2 4 (k331) (k332))))) (m2 26 (m2 12 (m2 6 (k333) (m2 4 (k334) (k335))) (m2 6 (k336) (m2 4 (k337) (k338)))) (m2 14 (m2 6 (k339) (m2 4 (k340) (k341))) (m2 8 (m2 4 (k342) (k343)) (m2 4 (k344) (k345))))))) (m2 98 (m2 48 (m2 24 (m2 12 (m2 6 (k346) (m2 4 (k347) (k348))) (m2 6 (k349) (m2 4 (k350) (k351)))) (m2 12 (m2 6 (k352) (m2 4 (k353) (k354))) (m2 6 (k355) (m2 4 (k356) (k357))))) (m2 24 (m2 12 (m2 6 (k358) (m2 4 (k359) (k360))) (m2 6 (k361) (m2 4 (k362) (k363)))) (m2 12 (m2 6 (k364) (m2 4 (k365) (k366))) (m2 6 (k367) (m2 4 (k368) (k369)))))) (m2 50 (m2 24 (m2 12 (m2 6 (k370) (m2 4 (k371) (k372))) (m2 6 (k373) (m2 4 (k374) (k375)))) (m2 12 (m2 6 (k376) (m2 4 (k377) (k378))) (m2 6 (k379) (m2 4 (k380) (k381))))) (m2 26 (m2 12 (m2 6 (k382) (m2 4 (k383) (k384))) (m2 6 (k385) (m2 4 (k386) (k387)))) (m2 14 (m2 6 (k388) (m2 4 (k389) (k390))) (m2 8 (m2 4 (k391) (k392)) (m2 4 (k393) (k394))))))))) (m2 311 (m2 196 (m2 98 (m2 48 (m2 24 (m2 12 (m2 6 (k395) (m2 4 (k396) (k397))) (m2 6 (k398) (m2 4 (k399) (k400)))) (m2 12 (m2 6 (k401) (m2 4 (k402) (k403))) (m2 6 (k404) (m2 4 (k405) (k406))))) (m2 24 (m2 12 (m2 6 (k407) (m2 4 (k408) (k409))) (m2 6 (k410) (m2 4 (k411) (k412)))) (m2 12 (m2 6 (k413) (m2 4 (k414) (k415))) (m2 6 (k416) (m2 4 (k417) (k418)))))) (m2 50 (m2 24 (m2 12 (m2 6 (k419) (m2 4 (k420) (k421))) (m2 6 (k422) (m2 4 (k423) (k424)))) (m2 12 (m2 6 (k425) (m2 4 (k426) (k427))) (m2 6 (k428) (m2 4 (k429) (k430))))) (m2 26 (m2 12 (m2 6 (k431) (m2 4 (k432) (k433))) (m2 6 (k434) (m2 4 (k435) (k436)))) (m2 14 (m2 6 (k437) (m2 4 (k438) (k439))) (m2 8 (m2 4 (k440) (k441)) (m2 4 (k442) (k443))))))) (m2 98 (m2 48 (m2 24 (m2 12 (m2 6 (k444) (m2 4 (k445) (k446))) (m2 6 (k447) (m2 4 (k448) (k449)))) (m2 12 (m2 6 (k450) (m2 4 (k451) (k452))) (m2 6 (k453) (m2 4 (k454) (k455))))) (m2 24 (m2 12 (m2 6 (k456) (m2 4 (k457) (k458))) (m2 6 (k459) (m2 4 (k460) (k461)))) (m2 12 (m2 6 (k462) (m2 4 (k463) (k464))) (m2 6 (k465) (m2 4 (k466) (k467)))))) (m2 50 (m2 24 (m2 12 (m2 6 (k468) (m2 4 (k469) (k470))) (m2 6 (k471) (m2 4 (k472) (k473)))) (m2 12 (m2 6 (k474) (m2 4 (k475) (k476))) (m2 6 (k477) (m2 4 (k478) (k479))))) (m2 26 (m2 12 (m2 6 (k480) (m2 4 (k481) (k482))) (m2 6 (k483) (m2 4 (k484) (k485)))) (m2 14 (m2 6 (k486) (m2 4 (k487) (k488))) (m2 8 (m2 4 (k489) (k490)) (m2 4 (k491) (k492)))))))) (m2 115 (m2 60 (m2 35 (m2 23 (m2 12 (m2 6 (k493) (m2 4 (k494) (k495))) (m2 6 (k496) (m2 4 (k497) (k498)))) (m2 11 (m2 6 (k499) (m2 4 (k500) (k501))) (m2 5 (k502) (m2 3 (k503) (k504))))) (m2 12 (m2 6 (m2 3 (k505) (m2 2 (k506) (k507))) (m2 3 (k508) (m2 2 (k509) (k510)))) (m2 6 (m2 3 (k511) (m2 2 (k512) (k513))) (m2 3 (k514) (m2 2 (k515) (k516)))))) (m2 25 (m2 12 (m2 6 (m2 3 (k517) (m2 2 (k518) (k519))) (m2 3 (k520) (m2 2 (k521) (k522)))) (m2 6 (m2 3 (k523) (m2 2 (k524) (k525))) (m2 3 (k526) (m2 2 (k527) (k528))))) (m2 13 (m2 6 (m2 3 (k529) (m2 2 (k530) (k531))) (m2 3 (k532) (m2 2 (k533) (k534)))) (m2 7 (m2 3 (k535) (m2 2 (k536) (k537))) (m2 4 (m2 2 (k538) (k539)) (m2 2 (k540) (k541))))))) (m2 55 (m2 24 (m2 12 (m2 6 (m2 3 (k542) (m2 2 (k543) (k544))) (m2 3 (k545) (m2 2 (k546) (k547)))) (m2 6 (m2 3 (k548) (m2 2 (k549) (k550))) (m2 3 (k551) (m2 2 (k552) (k553))))) (m2 12 (m2 6 (m2 3 (k554) (m2 2 (k555) (k556))) (m2 3 (k557) (m2 2 (k558) (k559)))) (m2 6 (m2 3 (k560) (m2 2 (k561) (k562))) (m2 3 (k563) (m2 2 (k564) (k565)))))) (m2 31 (m2 12 (m2 6 (m2 3 (k566) (m2 2 (k567) (k568))) (m2 3 (k569) (m2 2 (k570) (k571)))) (m2 6 (m2 3 (k572) (m2 2 (k573) (k574))) (m2 3 (k575) (m2 2 (k576) (k577))))) (m2 19 (m2 6 (m2 3 (k578) (m2 2 (k579) (k580))) (m2 3 (k581) (m2 2 (k582) (k583)))) (m2 13 (m2 3 (k584) (m2 2 (k585) (k586))) (m2 10 (m2 2 (k587) (k588)) (m2 8 (k589) (k590)))))))))
def baseData : BaseData := baseDataOfSegs seg0_raw seg1_raw seg2_raw
theorem baseData_valid : baseData.Valid splitMap := by
  have _b0 := bar_000.down
  have _b1 := bar_001.down
  have _b2 := bar_002.down
  have _b3 := bar_003.down
  have _b4 := bar_004.down
  have _b5 := bar_005.down
  have _b6 := bar_006.down
  have _b7 := bar_007.down
  have _b8 := bar_008.down
  have _b9 := bar_009.down
  have _b10 := bar_010.down
  have _b11 := bar_011.down
  have _b12 := bar_012.down
  have _b13 := bar_013.down
  have _b14 := bar_014.down
  have _b15 := bar_015.down
  have _b16 := bar_016.down
  have _b17 := bar_017.down
  have _b18 := bar_018.down
  have _b19 := bar_019.down
  have _b20 := bar_020.down
  have _b21 := bar_021.down
  have _b22 := bar_022.down
  have _b23 := bar_023.down
  have _b24 := bar_024.down
  have _b25 := bar_025.down
  have _b26 := bar_026.down
  have _b27 := bar_027.down
  have _b28 := bar_028.down
  have _b29 := bar_029.down
  have _b30 := bar_030.down
  have _b31 := bar_031.down
  have _b32 := bar_032.down
  have _b33 := bar_033.down
  have _b34 := bar_034.down
  have _b35 := bar_035.down
  have _b36 := bar_036.down
  have _b37 := bar_037.down
  have _b38 := bar_038.down
  have _b39 := bar_039.down
  have _b40 := bar_040.down
  have _b41 := bar_041.down
  have _b42 := bar_042.down
  have _b43 := bar_043.down
  have _b44 := bar_044.down
  have _b45 := bar_045.down
  have _b46 := bar_046.down
  have _b47 := bar_047.down
  have _b48 := bar_048.down
  have _b49 := bar_049.down
  have _b50 := bar_050.down
  have _b51 := bar_051.down
  have _b52 := bar_052.down
  have _b53 := bar_053.down
  have _b54 := bar_054.down
  have _b55 := bar_055.down
  have _b56 := bar_056.down
  have _b57 := bar_057.down
  have _b58 := bar_058.down
  have _b59 := bar_059.down
  have _b60 := bar_060.down
  have _b61 := bar_061.down
  have _b62 := bar_062.down
  have _b63 := bar_063.down
  have _b64 := bar_064.down
  have _b65 := bar_065.down
  have _b66 := bar_066.down
  have _b67 := bar_067.down
  have _b68 := bar_068.down
  have _b69 := bar_069.down
  have _b70 := bar_070.down
  have _b71 := bar_071.down
  have _b72 := bar_072.down
  have _b73 := bar_073.down
  exact baseDataOfSegs_valid seg0_raw_ok seg1_raw_ok seg2_raw_ok
theorem segs_merged_ok :
    RBlkOk 0 800 seg0_raw ∧ RBlkOk 800 800 seg1_raw ∧ RBlkOk 1600 800 seg2_raw :=
  ⟨seg0_raw_ok, seg1_raw_ok, seg2_raw_ok⟩
def stage1_done_bar : PLift (baseData.Valid splitMap) := ⟨baseData_valid⟩

end T784G4.Stage1

end
