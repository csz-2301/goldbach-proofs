import Conjectures.Erdos.P36.Regime2Eval

/-
Adapted from github.com/hhmm-umr/erdos-36-lower-bound
(commit f6e6945ff01d8a3170f05c0c16c5d9737f861df8).
Copyright 2026 The Erdos36LowerBound Authors.
Licensed under the Apache License, Version 2.0; you may not use this file
except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-!
# Pure-Kernel Certificate for Regime II Bin 1
-/


open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin1Cert

def bin1GamSin : List (Nat × Int) := [
  (1, Int.ofNat 503049529),
  (2, Int.negSucc 304739285),
  (3, Int.negSucc 20922564),
  (4, Int.ofNat 10725795),
  (5, Int.negSucc 8201925),
  (6, Int.ofNat 20300065),
  (7, Int.negSucc 348218142),
  (8, Int.negSucc 6581826),
  (9, Int.negSucc 8850951),
  (10, Int.negSucc 4076738),
  (11, Int.negSucc 3716169),
  (12, Int.ofNat 691200),
  (13, Int.negSucc 1051735)
]

def bin1Freqs : List FreqItem := [
  ⟨false, Int.ofNat 12301254, Int.ofNat 65647063, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 15116928, Int.ofNat 30803823, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 25910345, Int.ofNat 4371081, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 47027900, Int.ofNat 282383, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 49843574, Int.ofNat 85532, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 19027586, Int.ofNat 15528961, Int.negSucc 2147011224⟩,
  ⟨false, Int.ofNat 8547022, Int.ofNat 64440858, Int.negSucc 456084564⟩,
  ⟨false, Int.ofNat 21999687, Int.ofNat 5080214, Int.ofNat 65095303614⟩,
  ⟨false, Int.ofNat 32949530, Int.ofNat 573373, Int.negSucc 520991470⟩,
  ⟨false, Int.ofNat 33105956, Int.ofNat 846776, Int.negSucc 450628645⟩,
  ⟨false, Int.ofNat 39988715, Int.ofNat 433348, Int.ofNat 1850497335⟩,
  ⟨false, Int.ofNat 46871473, Int.ofNat 41406, Int.ofNat 10110422173⟩,
  ⟨false, Int.ofNat 47340752, Int.ofNat 65133, Int.negSucc 6496814549⟩,
  ⟨false, Int.ofNat 50000000, Int.ofNat 621, Int.negSucc 39754662639⟩,
  ⟨false, Int.ofNat 5731348, Int.ofNat 59146818, Int.ofNat 832733172⟩,
  ⟨false, Int.ofNat 5887774, Int.ofNat 278363642, Int.ofNat 1156959412⟩,
  ⟨false, Int.ofNat 8547022, Int.ofNat 67318975, Int.negSucc 547573713⟩,
  ⟨false, Int.ofNat 25910345, Int.ofNat 1562910, Int.negSucc 592315347⟩,
  ⟨false, Int.ofNat 32949530, Int.ofNat 1619587, Int.negSucc 121773676⟩,
  ⟨false, Int.ofNat 39832288, Int.ofNat 169910, Int.ofNat 696704348⟩,
  ⟨false, Int.ofNat 39988715, Int.ofNat 634855, Int.ofNat 925248668⟩,
  ⟨false, Int.ofNat 46715047, Int.ofNat 7774, Int.ofNat 2365699024⟩
]

def bin1Data : BinData where
  muLoNum := Int.ofNat 149
  muLoDen := Int.ofNat 20000
  muHiNum := Int.ofNat 121
  muHiDen := Int.ofNat 3125
  c0Num := Int.ofNat 593821236
  c1Num := Int.ofNat 212915093
  c2Num := Int.negSucc 316487963
  gamSin := bin1GamSin
  freqs := bin1Freqs
  b2Int := Int.ofNat 474

def bin1NumLo : Int := Int.ofNat 26176009921
def bin1DenHi : Int := Int.ofNat 68777695040

theorem h_bin1_b2 : checkB2 bin1Data = true := by decide
theorem h_bin1_numLo : checkNumLo bin1Data bin1NumLo = true := by decide
theorem h_bin1_ratio : 0 < bin1DenHi ∧ 38058 * bin1DenHi ≤ 100000 * bin1NumLo := by decide

def bin1Nodes_0 : List Int := [Int.negSucc 1023, Int.negSucc 991, Int.negSucc 959, Int.negSucc 943, Int.negSucc 927, Int.negSucc 919, Int.negSucc 911, Int.negSucc 907, Int.negSucc 903]
theorem h_bin1_c0 : checkChunk bin1Data (Int.negSucc 1023) (Int.negSucc 903) bin1Nodes_0 (Int.ofNat 0) = true := by decide
def bin1Nodes_1 : List Int := [Int.negSucc 903, Int.negSucc 899, Int.negSucc 895, Int.negSucc 893, Int.negSucc 891, Int.negSucc 889, Int.negSucc 887, Int.negSucc 885, Int.negSucc 883]
theorem h_bin1_c1 : checkChunk bin1Data (Int.negSucc 903) (Int.negSucc 883) bin1Nodes_1 (Int.ofNat 230011) = true := by decide
def bin1Nodes_2 : List Int := [Int.negSucc 883, Int.negSucc 881, Int.negSucc 879, Int.negSucc 877, Int.negSucc 875, Int.negSucc 873, Int.negSucc 871, Int.negSucc 869, Int.negSucc 868]
theorem h_bin1_c2 : checkChunk bin1Data (Int.negSucc 883) (Int.negSucc 868) bin1Nodes_2 (Int.ofNat 1777217) = true := by decide
def bin1Nodes_3 : List Int := [Int.negSucc 868, Int.negSucc 867, Int.negSucc 866, Int.negSucc 865, Int.negSucc 863, Int.negSucc 861, Int.negSucc 859, Int.negSucc 857, Int.negSucc 855]
theorem h_bin1_c3 : checkChunk bin1Data (Int.negSucc 868) (Int.negSucc 855) bin1Nodes_3 (Int.ofNat 833816) = true := by decide
def bin1Nodes_4 : List Int := [Int.negSucc 855, Int.negSucc 853, Int.negSucc 851, Int.negSucc 849, Int.negSucc 847, Int.negSucc 845, Int.negSucc 844, Int.negSucc 843, Int.negSucc 841]
theorem h_bin1_c4 : checkChunk bin1Data (Int.negSucc 855) (Int.negSucc 841) bin1Nodes_4 (Int.ofNat 1033136) = true := by decide
def bin1Nodes_5 : List Int := [Int.negSucc 841, Int.negSucc 839, Int.negSucc 837, Int.negSucc 835, Int.negSucc 833, Int.negSucc 831, Int.negSucc 829, Int.negSucc 827, Int.negSucc 825]
theorem h_bin1_c5 : checkChunk bin1Data (Int.negSucc 841) (Int.negSucc 825) bin1Nodes_5 (Int.ofNat 1873526) = true := by decide
def bin1Nodes_6 : List Int := [Int.negSucc 825, Int.negSucc 823, Int.negSucc 821, Int.negSucc 819, Int.negSucc 817, Int.negSucc 815, Int.negSucc 814, Int.negSucc 813, Int.negSucc 812]
theorem h_bin1_c6 : checkChunk bin1Data (Int.negSucc 825) (Int.negSucc 812) bin1Nodes_6 (Int.ofNat 1316162) = true := by decide
def bin1Nodes_7 : List Int := [Int.negSucc 812, Int.negSucc 811, Int.negSucc 810, Int.negSucc 809, Int.negSucc 808, Int.negSucc 807, Int.negSucc 806, Int.negSucc 805, Int.negSucc 804]
theorem h_bin1_c7 : checkChunk bin1Data (Int.negSucc 812) (Int.negSucc 804) bin1Nodes_7 (Int.ofNat 200593) = true := by decide
def bin1Nodes_8 : List Int := [Int.negSucc 804, Int.negSucc 803, Int.negSucc 802, Int.negSucc 801, Int.negSucc 800, Int.negSucc 799, Int.negSucc 798, Int.negSucc 797, Int.negSucc 796]
theorem h_bin1_c8 : checkChunk bin1Data (Int.negSucc 804) (Int.negSucc 796) bin1Nodes_8 (Int.ofNat 182330) = true := by decide
def bin1Nodes_9 : List Int := [Int.negSucc 796, Int.negSucc 795, Int.negSucc 794, Int.negSucc 793, Int.negSucc 792, Int.negSucc 791, Int.negSucc 790, Int.negSucc 789, Int.negSucc 788]
theorem h_bin1_c9 : checkChunk bin1Data (Int.negSucc 796) (Int.negSucc 788) bin1Nodes_9 (Int.ofNat 193637) = true := by decide
def bin1Nodes_10 : List Int := [Int.negSucc 788, Int.negSucc 787, Int.negSucc 786, Int.negSucc 785, Int.negSucc 783, Int.negSucc 781, Int.negSucc 779, Int.negSucc 777, Int.negSucc 775]
theorem h_bin1_c10 : checkChunk bin1Data (Int.negSucc 788) (Int.negSucc 775) bin1Nodes_10 (Int.ofNat 1279953) = true := by decide
def bin1Nodes_11 : List Int := [Int.negSucc 775, Int.negSucc 773, Int.negSucc 771, Int.negSucc 769, Int.negSucc 767, Int.negSucc 765, Int.negSucc 763, Int.negSucc 761, Int.negSucc 760]
theorem h_bin1_c11 : checkChunk bin1Data (Int.negSucc 775) (Int.negSucc 760) bin1Nodes_11 (Int.ofNat 1735968) = true := by decide
def bin1Nodes_12 : List Int := [Int.negSucc 760, Int.negSucc 759, Int.negSucc 758, Int.negSucc 757, Int.negSucc 756, Int.negSucc 755, Int.negSucc 754, Int.negSucc 753, Int.negSucc 752]
theorem h_bin1_c12 : checkChunk bin1Data (Int.negSucc 760) (Int.negSucc 752) bin1Nodes_12 (Int.ofNat 234213) = true := by decide
def bin1Nodes_13 : List Int := [Int.negSucc 752, Int.negSucc 751, Int.negSucc 750, Int.negSucc 749, Int.negSucc 748, Int.negSucc 747, Int.negSucc 746, Int.negSucc 745, Int.negSucc 744]
theorem h_bin1_c13 : checkChunk bin1Data (Int.negSucc 752) (Int.negSucc 744) bin1Nodes_13 (Int.ofNat 225451) = true := by decide
def bin1Nodes_14 : List Int := [Int.negSucc 744, Int.negSucc 743, Int.negSucc 742, Int.negSucc 741, Int.negSucc 740, Int.negSucc 739, Int.negSucc 738, Int.negSucc 737, Int.negSucc 736]
theorem h_bin1_c14 : checkChunk bin1Data (Int.negSucc 744) (Int.negSucc 736) bin1Nodes_14 (Int.ofNat 225637) = true := by decide
def bin1Nodes_15 : List Int := [Int.negSucc 736, Int.negSucc 735, Int.negSucc 734, Int.negSucc 733, Int.negSucc 732, Int.negSucc 731, Int.negSucc 730, Int.negSucc 729, Int.negSucc 728]
theorem h_bin1_c15 : checkChunk bin1Data (Int.negSucc 736) (Int.negSucc 728) bin1Nodes_15 (Int.ofNat 233626) = true := by decide
def bin1Nodes_16 : List Int := [Int.negSucc 728, Int.negSucc 727, Int.negSucc 725, Int.negSucc 723, Int.negSucc 721, Int.negSucc 719, Int.negSucc 717, Int.negSucc 715, Int.negSucc 713]
theorem h_bin1_c16 : checkChunk bin1Data (Int.negSucc 728) (Int.negSucc 713) bin1Nodes_16 (Int.ofNat 1733720) = true := by decide
def bin1Nodes_17 : List Int := [Int.negSucc 713, Int.negSucc 711, Int.negSucc 709, Int.negSucc 708, Int.negSucc 707, Int.negSucc 706, Int.negSucc 705, Int.negSucc 704, Int.negSucc 703]
theorem h_bin1_c17 : checkChunk bin1Data (Int.negSucc 713) (Int.negSucc 703) bin1Nodes_17 (Int.ofNat 671039) = true := by decide
def bin1Nodes_18 : List Int := [Int.negSucc 703, Int.negSucc 702, Int.negSucc 701, Int.negSucc 700, Int.negSucc 699, Int.negSucc 698, Int.negSucc 697, Int.negSucc 696, Int.negSucc 695]
theorem h_bin1_c18 : checkChunk bin1Data (Int.negSucc 703) (Int.negSucc 695) bin1Nodes_18 (Int.ofNat 239693) = true := by decide
def bin1Nodes_19 : List Int := [Int.negSucc 695, Int.negSucc 694, Int.negSucc 693, Int.negSucc 692, Int.negSucc 691, Int.negSucc 690, Int.negSucc 689, Int.negSucc 688, Int.negSucc 687]
theorem h_bin1_c19 : checkChunk bin1Data (Int.negSucc 695) (Int.negSucc 687) bin1Nodes_19 (Int.ofNat 236277) = true := by decide
def bin1Nodes_20 : List Int := [Int.negSucc 687, Int.negSucc 686, Int.negSucc 685, Int.negSucc 684, Int.negSucc 683, Int.negSucc 682, Int.negSucc 681, Int.negSucc 680, Int.negSucc 679]
theorem h_bin1_c20 : checkChunk bin1Data (Int.negSucc 687) (Int.negSucc 679) bin1Nodes_20 (Int.ofNat 237425) = true := by decide
def bin1Nodes_21 : List Int := [Int.negSucc 679, Int.negSucc 678, Int.negSucc 677, Int.negSucc 676, Int.negSucc 675, Int.negSucc 674, Int.negSucc 673, Int.negSucc 672, Int.negSucc 671]
theorem h_bin1_c21 : checkChunk bin1Data (Int.negSucc 679) (Int.negSucc 671) bin1Nodes_21 (Int.ofNat 241924) = true := by decide
def bin1Nodes_22 : List Int := [Int.negSucc 671, Int.negSucc 670, Int.negSucc 669, Int.negSucc 668, Int.negSucc 667, Int.negSucc 665, Int.negSucc 663, Int.negSucc 661, Int.negSucc 659]
theorem h_bin1_c22 : checkChunk bin1Data (Int.negSucc 671) (Int.negSucc 659) bin1Nodes_22 (Int.ofNat 1097907) = true := by decide
def bin1Nodes_23 : List Int := [Int.negSucc 659, Int.negSucc 657, Int.negSucc 656, Int.negSucc 655, Int.negSucc 654, Int.negSucc 653, Int.negSucc 652, Int.negSucc 651, Int.negSucc 650]
theorem h_bin1_c23 : checkChunk bin1Data (Int.negSucc 659) (Int.negSucc 650) bin1Nodes_23 (Int.ofNat 458585) = true := by decide
def bin1Nodes_24 : List Int := [Int.negSucc 650, Int.negSucc 649, Int.negSucc 648, Int.negSucc 647, Int.negSucc 646, Int.negSucc 645, Int.negSucc 644, Int.negSucc 643, Int.negSucc 642]
theorem h_bin1_c24 : checkChunk bin1Data (Int.negSucc 650) (Int.negSucc 642) bin1Nodes_24 (Int.ofNat 241681) = true := by decide
def bin1Nodes_25 : List Int := [Int.negSucc 642, Int.negSucc 641, Int.negSucc 640, Int.negSucc 639, Int.negSucc 638, Int.negSucc 637, Int.negSucc 636, Int.negSucc 635, Int.negSucc 634]
theorem h_bin1_c25 : checkChunk bin1Data (Int.negSucc 642) (Int.negSucc 634) bin1Nodes_25 (Int.ofNat 238393) = true := by decide
def bin1Nodes_26 : List Int := [Int.negSucc 634, Int.negSucc 633, Int.negSucc 632, Int.negSucc 631, Int.negSucc 630, Int.negSucc 629, Int.negSucc 628, Int.negSucc 627, Int.negSucc 626]
theorem h_bin1_c26 : checkChunk bin1Data (Int.negSucc 634) (Int.negSucc 626) bin1Nodes_26 (Int.ofNat 238221) = true := by decide
def bin1Nodes_27 : List Int := [Int.negSucc 626, Int.negSucc 625, Int.negSucc 624, Int.negSucc 623, Int.negSucc 622, Int.negSucc 621, Int.negSucc 620, Int.negSucc 619, Int.negSucc 618]
theorem h_bin1_c27 : checkChunk bin1Data (Int.negSucc 626) (Int.negSucc 618) bin1Nodes_27 (Int.ofNat 241141) = true := by decide
def bin1Nodes_28 : List Int := [Int.negSucc 618, Int.negSucc 617, Int.negSucc 616, Int.negSucc 615, Int.negSucc 614, Int.negSucc 613, Int.negSucc 612, Int.negSucc 611, Int.negSucc 610]
theorem h_bin1_c28 : checkChunk bin1Data (Int.negSucc 618) (Int.negSucc 610) bin1Nodes_28 (Int.ofNat 244889) = true := by decide
def bin1Nodes_29 : List Int := [Int.negSucc 610, Int.negSucc 609, Int.negSucc 607, Int.negSucc 605, Int.negSucc 603, Int.negSucc 601, Int.negSucc 600, Int.negSucc 599, Int.negSucc 598]
theorem h_bin1_c29 : checkChunk bin1Data (Int.negSucc 610) (Int.negSucc 598) bin1Nodes_29 (Int.ofNat 1097945) = true := by decide
def bin1Nodes_30 : List Int := [Int.negSucc 598, Int.negSucc 597, Int.negSucc 596, Int.negSucc 595, Int.negSucc 594, Int.negSucc 593, Int.negSucc 592, Int.negSucc 591, Int.negSucc 590]
theorem h_bin1_c30 : checkChunk bin1Data (Int.negSucc 598) (Int.negSucc 590) bin1Nodes_30 (Int.ofNat 244267) = true := by decide
def bin1Nodes_31 : List Int := [Int.negSucc 590, Int.negSucc 589, Int.negSucc 588, Int.negSucc 587, Int.negSucc 586, Int.negSucc 585, Int.negSucc 584, Int.negSucc 583, Int.negSucc 582]
theorem h_bin1_c31 : checkChunk bin1Data (Int.negSucc 590) (Int.negSucc 582) bin1Nodes_31 (Int.ofNat 241358) = true := by decide
def bin1Nodes_32 : List Int := [Int.negSucc 582, Int.negSucc 581, Int.negSucc 580, Int.negSucc 579, Int.negSucc 578, Int.negSucc 577, Int.negSucc 576, Int.negSucc 575, Int.negSucc 574]
theorem h_bin1_c32 : checkChunk bin1Data (Int.negSucc 582) (Int.negSucc 574) bin1Nodes_32 (Int.ofNat 240243) = true := by decide
def bin1Nodes_33 : List Int := [Int.negSucc 574, Int.negSucc 573, Int.negSucc 572, Int.negSucc 571, Int.negSucc 570, Int.negSucc 569, Int.negSucc 568, Int.negSucc 567, Int.negSucc 566]
theorem h_bin1_c33 : checkChunk bin1Data (Int.negSucc 574) (Int.negSucc 566) bin1Nodes_33 (Int.ofNat 241845) = true := by decide
def bin1Nodes_34 : List Int := [Int.negSucc 566, Int.negSucc 565, Int.negSucc 564, Int.negSucc 563, Int.negSucc 562, Int.negSucc 561, Int.negSucc 560, Int.negSucc 559, Int.negSucc 558]
theorem h_bin1_c34 : checkChunk bin1Data (Int.negSucc 566) (Int.negSucc 558) bin1Nodes_34 (Int.ofNat 244934) = true := by decide
def bin1Nodes_35 : List Int := [Int.negSucc 558, Int.negSucc 557, Int.negSucc 556, Int.negSucc 555, Int.negSucc 554, Int.negSucc 553, Int.negSucc 552, Int.negSucc 551, Int.negSucc 549]
theorem h_bin1_c35 : checkChunk bin1Data (Int.negSucc 558) (Int.negSucc 549) bin1Nodes_35 (Int.ofNat 460048) = true := by decide
def bin1Nodes_36 : List Int := [Int.negSucc 549, Int.negSucc 548, Int.negSucc 547, Int.negSucc 545, Int.negSucc 544, Int.negSucc 543, Int.negSucc 542, Int.negSucc 541, Int.negSucc 540]
theorem h_bin1_c36 : checkChunk bin1Data (Int.negSucc 549) (Int.negSucc 540) bin1Nodes_36 (Int.ofNat 459134) = true := by decide
def bin1Nodes_37 : List Int := [Int.negSucc 540, Int.negSucc 539, Int.negSucc 538, Int.negSucc 537, Int.negSucc 536, Int.negSucc 535, Int.negSucc 534, Int.negSucc 533, Int.negSucc 532]
theorem h_bin1_c37 : checkChunk bin1Data (Int.negSucc 540) (Int.negSucc 532) bin1Nodes_37 (Int.ofNat 243387) = true := by decide
def bin1Nodes_38 : List Int := [Int.negSucc 532, Int.negSucc 531, Int.negSucc 530, Int.negSucc 529, Int.negSucc 528, Int.negSucc 527, Int.negSucc 526, Int.negSucc 525, Int.negSucc 524]
theorem h_bin1_c38 : checkChunk bin1Data (Int.negSucc 532) (Int.negSucc 524) bin1Nodes_38 (Int.ofNat 241253) = true := by decide
def bin1Nodes_39 : List Int := [Int.negSucc 524, Int.negSucc 523, Int.negSucc 522, Int.negSucc 521, Int.negSucc 520, Int.negSucc 519, Int.negSucc 518, Int.negSucc 517, Int.negSucc 516]
theorem h_bin1_c39 : checkChunk bin1Data (Int.negSucc 524) (Int.negSucc 516) bin1Nodes_39 (Int.ofNat 241857) = true := by decide
def bin1Nodes_40 : List Int := [Int.negSucc 516, Int.negSucc 515, Int.negSucc 514, Int.negSucc 513, Int.negSucc 512, Int.negSucc 511, Int.negSucc 510, Int.negSucc 509, Int.negSucc 508]
theorem h_bin1_c40 : checkChunk bin1Data (Int.negSucc 516) (Int.negSucc 508) bin1Nodes_40 (Int.ofNat 245189) = true := by decide
def bin1Nodes_41 : List Int := [Int.negSucc 508, Int.negSucc 507, Int.negSucc 506, Int.negSucc 505, Int.negSucc 504, Int.negSucc 503, Int.negSucc 501, Int.negSucc 499, Int.negSucc 497]
theorem h_bin1_c41 : checkChunk bin1Data (Int.negSucc 508) (Int.negSucc 497) bin1Nodes_41 (Int.ofNat 889008) = true := by decide
def bin1Nodes_42 : List Int := [Int.negSucc 497, Int.negSucc 495, Int.negSucc 493, Int.negSucc 492, Int.negSucc 491, Int.negSucc 490, Int.negSucc 489, Int.negSucc 488, Int.negSucc 487]
theorem h_bin1_c42 : checkChunk bin1Data (Int.negSucc 497) (Int.negSucc 487) bin1Nodes_42 (Int.ofNat 676303) = true := by decide
def bin1Nodes_43 : List Int := [Int.negSucc 487, Int.negSucc 486, Int.negSucc 485, Int.negSucc 484, Int.negSucc 483, Int.negSucc 482, Int.negSucc 481, Int.negSucc 480, Int.negSucc 479]
theorem h_bin1_c43 : checkChunk bin1Data (Int.negSucc 487) (Int.negSucc 479) bin1Nodes_43 (Int.ofNat 246036) = true := by decide
def bin1Nodes_44 : List Int := [Int.negSucc 479, Int.negSucc 478, Int.negSucc 477, Int.negSucc 476, Int.negSucc 475, Int.negSucc 474, Int.negSucc 473, Int.negSucc 472, Int.negSucc 471]
theorem h_bin1_c44 : checkChunk bin1Data (Int.negSucc 479) (Int.negSucc 471) bin1Nodes_44 (Int.ofNat 242561) = true := by decide
def bin1Nodes_45 : List Int := [Int.negSucc 471, Int.negSucc 470, Int.negSucc 469, Int.negSucc 468, Int.negSucc 467, Int.negSucc 466, Int.negSucc 465, Int.negSucc 464, Int.negSucc 463]
theorem h_bin1_c45 : checkChunk bin1Data (Int.negSucc 471) (Int.negSucc 463) bin1Nodes_45 (Int.ofNat 242387) = true := by decide
def bin1Nodes_46 : List Int := [Int.negSucc 463, Int.negSucc 462, Int.negSucc 461, Int.negSucc 460, Int.negSucc 459, Int.negSucc 458, Int.negSucc 457, Int.negSucc 456, Int.negSucc 455]
theorem h_bin1_c46 : checkChunk bin1Data (Int.negSucc 463) (Int.negSucc 455) bin1Nodes_46 (Int.ofNat 246345) = true := by decide
def bin1Nodes_47 : List Int := [Int.negSucc 455, Int.negSucc 454, Int.negSucc 453, Int.negSucc 452, Int.negSucc 451, Int.negSucc 450, Int.negSucc 449, Int.negSucc 447, Int.negSucc 445]
theorem h_bin1_c47 : checkChunk bin1Data (Int.negSucc 455) (Int.negSucc 445) bin1Nodes_47 (Int.ofNat 679510) = true := by decide
def bin1Nodes_48 : List Int := [Int.negSucc 445, Int.negSucc 443, Int.negSucc 441, Int.negSucc 439, Int.negSucc 437, Int.negSucc 435, Int.negSucc 433, Int.negSucc 432, Int.negSucc 431]
theorem h_bin1_c48 : checkChunk bin1Data (Int.negSucc 445) (Int.negSucc 431) bin1Nodes_48 (Int.ofNat 1535515) = true := by decide
def bin1Nodes_49 : List Int := [Int.negSucc 431, Int.negSucc 430, Int.negSucc 429, Int.negSucc 428, Int.negSucc 427, Int.negSucc 426, Int.negSucc 425, Int.negSucc 424, Int.negSucc 423]
theorem h_bin1_c49 : checkChunk bin1Data (Int.negSucc 431) (Int.negSucc 423) bin1Nodes_49 (Int.ofNat 246372) = true := by decide
def bin1Nodes_50 : List Int := [Int.negSucc 423, Int.negSucc 422, Int.negSucc 421, Int.negSucc 420, Int.negSucc 419, Int.negSucc 418, Int.negSucc 417, Int.negSucc 416, Int.negSucc 415]
theorem h_bin1_c50 : checkChunk bin1Data (Int.negSucc 423) (Int.negSucc 415) bin1Nodes_50 (Int.ofNat 242292) = true := by decide
def bin1Nodes_51 : List Int := [Int.negSucc 415, Int.negSucc 414, Int.negSucc 413, Int.negSucc 412, Int.negSucc 411, Int.negSucc 410, Int.negSucc 409, Int.negSucc 408, Int.negSucc 407]
theorem h_bin1_c51 : checkChunk bin1Data (Int.negSucc 415) (Int.negSucc 407) bin1Nodes_51 (Int.ofNat 245153) = true := by decide
def bin1Nodes_52 : List Int := [Int.negSucc 407, Int.negSucc 406, Int.negSucc 405, Int.negSucc 404, Int.negSucc 403, Int.negSucc 402, Int.negSucc 401, Int.negSucc 400, Int.negSucc 399]
theorem h_bin1_c52 : checkChunk bin1Data (Int.negSucc 407) (Int.negSucc 399) bin1Nodes_52 (Int.ofNat 254881) = true := by decide
def bin1Nodes_53 : List Int := [Int.negSucc 399, Int.negSucc 397, Int.negSucc 395, Int.negSucc 393, Int.negSucc 391, Int.negSucc 389, Int.negSucc 387, Int.negSucc 385, Int.negSucc 383]
theorem h_bin1_c53 : checkChunk bin1Data (Int.negSucc 399) (Int.negSucc 383) bin1Nodes_53 (Int.ofNat 1986943) = true := by decide
def bin1Nodes_54 : List Int := [Int.negSucc 383, Int.negSucc 381, Int.negSucc 379, Int.negSucc 378, Int.negSucc 377, Int.negSucc 376, Int.negSucc 375, Int.negSucc 374, Int.negSucc 373]
theorem h_bin1_c54 : checkChunk bin1Data (Int.negSucc 383) (Int.negSucc 373) bin1Nodes_54 (Int.ofNat 681843) = true := by decide
def bin1Nodes_55 : List Int := [Int.negSucc 373, Int.negSucc 372, Int.negSucc 371, Int.negSucc 370, Int.negSucc 369, Int.negSucc 368, Int.negSucc 367, Int.negSucc 366, Int.negSucc 365]
theorem h_bin1_c55 : checkChunk bin1Data (Int.negSucc 373) (Int.negSucc 365) bin1Nodes_55 (Int.ofNat 243286) = true := by decide
def bin1Nodes_56 : List Int := [Int.negSucc 365, Int.negSucc 364, Int.negSucc 363, Int.negSucc 362, Int.negSucc 361, Int.negSucc 360, Int.negSucc 359, Int.negSucc 358, Int.negSucc 357]
theorem h_bin1_c56 : checkChunk bin1Data (Int.negSucc 365) (Int.negSucc 357) bin1Nodes_56 (Int.ofNat 256441) = true := by decide
def bin1Nodes_57 : List Int := [Int.negSucc 357, Int.negSucc 356, Int.negSucc 355, Int.negSucc 354, Int.negSucc 353, Int.negSucc 352, Int.negSucc 351, Int.negSucc 350, Int.negSucc 349]
theorem h_bin1_c57 : checkChunk bin1Data (Int.negSucc 357) (Int.negSucc 349) bin1Nodes_57 (Int.ofNat 302069) = true := by decide
def bin1Nodes_58 : List Int := [Int.negSucc 349, Int.negSucc 347, Int.negSucc 345, Int.negSucc 343, Int.negSucc 341, Int.negSucc 339, Int.negSucc 337, Int.negSucc 335, Int.negSucc 333]
theorem h_bin1_c58 : checkChunk bin1Data (Int.negSucc 349) (Int.negSucc 333) bin1Nodes_58 (Int.ofNat 2211247) = true := by decide
def bin1Nodes_59 : List Int := [Int.negSucc 333, Int.negSucc 331, Int.negSucc 329, Int.negSucc 327, Int.negSucc 325, Int.negSucc 324, Int.negSucc 323, Int.negSucc 322, Int.negSucc 321]
theorem h_bin1_c59 : checkChunk bin1Data (Int.negSucc 333) (Int.negSucc 321) bin1Nodes_59 (Int.ofNat 1215723) = true := by decide
def bin1Nodes_60 : List Int := [Int.negSucc 321, Int.negSucc 320, Int.negSucc 319, Int.negSucc 318, Int.negSucc 317, Int.negSucc 316, Int.negSucc 315, Int.negSucc 314, Int.negSucc 313]
theorem h_bin1_c60 : checkChunk bin1Data (Int.negSucc 321) (Int.negSucc 313) bin1Nodes_60 (Int.ofNat 255650) = true := by decide
def bin1Nodes_61 : List Int := [Int.negSucc 313, Int.negSucc 312, Int.negSucc 311, Int.negSucc 310, Int.negSucc 309, Int.negSucc 308, Int.negSucc 307, Int.negSucc 306, Int.negSucc 305]
theorem h_bin1_c61 : checkChunk bin1Data (Int.negSucc 313) (Int.negSucc 305) bin1Nodes_61 (Int.ofNat 434167) = true := by decide
def bin1Nodes_62 : List Int := [Int.negSucc 305, Int.negSucc 304, Int.negSucc 303, Int.negSucc 301, Int.negSucc 299, Int.negSucc 297, Int.negSucc 295, Int.negSucc 293, Int.negSucc 291]
theorem h_bin1_c62 : checkChunk bin1Data (Int.negSucc 305) (Int.negSucc 291) bin1Nodes_62 (Int.ofNat 4566039) = true := by decide
def bin1Nodes_63 : List Int := [Int.negSucc 291, Int.negSucc 287, Int.negSucc 283, Int.negSucc 279, Int.negSucc 271, Int.negSucc 263, Int.negSucc 255, Int.negSucc 239, Int.negSucc 223]
theorem h_bin1_c63 : checkChunk bin1Data (Int.negSucc 291) (Int.negSucc 223) bin1Nodes_63 (Int.ofNat 607682913) = true := by decide
def bin1Nodes_64 : List Int := [Int.negSucc 223, Int.negSucc 207, Int.negSucc 191, Int.negSucc 159, Int.negSucc 127, Int.negSucc 111, Int.negSucc 95, Int.negSucc 79, Int.negSucc 63]
theorem h_bin1_c64 : checkChunk bin1Data (Int.negSucc 223) (Int.negSucc 63) bin1Nodes_64 (Int.ofNat 4923567684) = true := by decide
def bin1Nodes_65 : List Int := [Int.negSucc 63, Int.negSucc 47, Int.negSucc 31, Int.negSucc 23, Int.negSucc 15, Int.negSucc 11, Int.negSucc 9, Int.negSucc 7, Int.negSucc 6]
theorem h_bin1_c65 : checkChunk bin1Data (Int.negSucc 63) (Int.negSucc 6) bin1Nodes_65 (Int.ofNat 540430515) = true := by decide
def bin1Nodes_66 : List Int := [Int.negSucc 6, Int.negSucc 5, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 2, Int.ofNat 4, Int.ofNat 6, Int.ofNat 7]
theorem h_bin1_c66 : checkChunk bin1Data (Int.negSucc 6) (Int.ofNat 7) bin1Nodes_66 (Int.ofNat 759089) = true := by decide
def bin1Nodes_67 : List Int := [Int.ofNat 7, Int.ofNat 8, Int.ofNat 12, Int.ofNat 16, Int.ofNat 24, Int.ofNat 32, Int.ofNat 48, Int.ofNat 64, Int.ofNat 96]
theorem h_bin1_c67 : checkChunk bin1Data (Int.ofNat 7) (Int.ofNat 96) bin1Nodes_67 (Int.ofNat 4280297899) = true := by decide
def bin1Nodes_68 : List Int := [Int.ofNat 96, Int.ofNat 128, Int.ofNat 192, Int.ofNat 256, Int.ofNat 320, Int.ofNat 352, Int.ofNat 384, Int.ofNat 416, Int.ofNat 448]
theorem h_bin1_c68 : checkChunk bin1Data (Int.ofNat 96) (Int.ofNat 448) bin1Nodes_68 (Int.ofNat 57256864460) = true := by decide
def bin1Nodes_69 : List Int := [Int.ofNat 448, Int.ofNat 464, Int.ofNat 480, Int.ofNat 488, Int.ofNat 496, Int.ofNat 504, Int.ofNat 508, Int.ofNat 512, Int.ofNat 514]
theorem h_bin1_c69 : checkChunk bin1Data (Int.ofNat 448) (Int.ofNat 514) bin1Nodes_69 (Int.ofNat 1099902313) = true := by decide
def bin1Nodes_70 : List Int := [Int.ofNat 514, Int.ofNat 516, Int.ofNat 518, Int.ofNat 520, Int.ofNat 522, Int.ofNat 523, Int.ofNat 524, Int.ofNat 525, Int.ofNat 526]
theorem h_bin1_c70 : checkChunk bin1Data (Int.ofNat 514) (Int.ofNat 526) bin1Nodes_70 (Int.ofNat 3000949) = true := by decide
def bin1Nodes_71 : List Int := [Int.ofNat 526, Int.ofNat 527, Int.ofNat 528, Int.ofNat 529, Int.ofNat 530, Int.ofNat 531, Int.ofNat 532, Int.ofNat 533, Int.ofNat 534]
theorem h_bin1_c71 : checkChunk bin1Data (Int.ofNat 526) (Int.ofNat 534) bin1Nodes_71 (Int.ofNat 227724) = true := by decide
def bin1Nodes_72 : List Int := [Int.ofNat 534, Int.ofNat 535, Int.ofNat 536, Int.ofNat 537, Int.ofNat 538, Int.ofNat 539, Int.ofNat 540, Int.ofNat 542, Int.ofNat 543]
theorem h_bin1_c72 : checkChunk bin1Data (Int.ofNat 534) (Int.ofNat 543) bin1Nodes_72 (Int.ofNat 558663) = true := by decide
def bin1Nodes_73 : List Int := [Int.ofNat 543, Int.ofNat 544, Int.ofNat 545, Int.ofNat 546, Int.ofNat 547, Int.ofNat 548, Int.ofNat 549, Int.ofNat 550, Int.ofNat 551]
theorem h_bin1_c73 : checkChunk bin1Data (Int.ofNat 543) (Int.ofNat 551) bin1Nodes_73 (Int.ofNat 430639) = true := by decide
def bin1Nodes_74 : List Int := [Int.ofNat 551, Int.ofNat 552, Int.ofNat 553, Int.ofNat 554, Int.ofNat 555, Int.ofNat 556, Int.ofNat 557, Int.ofNat 558, Int.ofNat 559]
theorem h_bin1_c74 : checkChunk bin1Data (Int.ofNat 551) (Int.ofNat 559) bin1Nodes_74 (Int.ofNat 476960) = true := by decide
def bin1Nodes_75 : List Int := [Int.ofNat 559, Int.ofNat 560, Int.ofNat 561, Int.ofNat 562, Int.ofNat 563, Int.ofNat 564, Int.ofNat 565, Int.ofNat 566, Int.ofNat 567]
theorem h_bin1_c75 : checkChunk bin1Data (Int.ofNat 559) (Int.ofNat 567) bin1Nodes_75 (Int.ofNat 369601) = true := by decide
def bin1Nodes_76 : List Int := [Int.ofNat 567, Int.ofNat 568, Int.ofNat 569, Int.ofNat 570, Int.ofNat 571, Int.ofNat 572, Int.ofNat 573, Int.ofNat 574, Int.ofNat 575]
theorem h_bin1_c76 : checkChunk bin1Data (Int.ofNat 567) (Int.ofNat 575) bin1Nodes_76 (Int.ofNat 339286) = true := by decide
def bin1Nodes_77 : List Int := [Int.ofNat 575, Int.ofNat 576, Int.ofNat 577, Int.ofNat 578, Int.ofNat 579, Int.ofNat 580, Int.ofNat 581, Int.ofNat 582, Int.ofNat 583]
theorem h_bin1_c77 : checkChunk bin1Data (Int.ofNat 575) (Int.ofNat 583) bin1Nodes_77 (Int.ofNat 217847) = true := by decide
def bin1Nodes_78 : List Int := [Int.ofNat 583, Int.ofNat 584, Int.ofNat 585, Int.ofNat 586, Int.ofNat 587, Int.ofNat 588, Int.ofNat 589, Int.ofNat 590, Int.ofNat 591]
theorem h_bin1_c78 : checkChunk bin1Data (Int.ofNat 583) (Int.ofNat 591) bin1Nodes_78 (Int.ofNat 217349) = true := by decide
def bin1Nodes_79 : List Int := [Int.ofNat 591, Int.ofNat 592, Int.ofNat 593, Int.ofNat 594, Int.ofNat 596, Int.ofNat 598, Int.ofNat 600, Int.ofNat 602, Int.ofNat 604]
theorem h_bin1_c79 : checkChunk bin1Data (Int.ofNat 591) (Int.ofNat 604) bin1Nodes_79 (Int.ofNat 1403148) = true := by decide
def bin1Nodes_80 : List Int := [Int.ofNat 604, Int.ofNat 606, Int.ofNat 608, Int.ofNat 610, Int.ofNat 612, Int.ofNat 614, Int.ofNat 616, Int.ofNat 618, Int.ofNat 620]
theorem h_bin1_c80 : checkChunk bin1Data (Int.ofNat 604) (Int.ofNat 620) bin1Nodes_80 (Int.ofNat 2124894) = true := by decide
def bin1Nodes_81 : List Int := [Int.ofNat 620, Int.ofNat 621, Int.ofNat 622, Int.ofNat 623, Int.ofNat 624, Int.ofNat 625, Int.ofNat 626, Int.ofNat 627, Int.ofNat 628]
theorem h_bin1_c81 : checkChunk bin1Data (Int.ofNat 620) (Int.ofNat 628) bin1Nodes_81 (Int.ofNat 263537) = true := by decide
def bin1Nodes_82 : List Int := [Int.ofNat 628, Int.ofNat 629, Int.ofNat 630, Int.ofNat 631, Int.ofNat 632, Int.ofNat 633, Int.ofNat 634, Int.ofNat 635, Int.ofNat 636]
theorem h_bin1_c82 : checkChunk bin1Data (Int.ofNat 628) (Int.ofNat 636) bin1Nodes_82 (Int.ofNat 224216) = true := by decide
def bin1Nodes_83 : List Int := [Int.ofNat 636, Int.ofNat 637, Int.ofNat 638, Int.ofNat 639, Int.ofNat 640, Int.ofNat 641, Int.ofNat 642, Int.ofNat 643, Int.ofNat 644]
theorem h_bin1_c83 : checkChunk bin1Data (Int.ofNat 636) (Int.ofNat 644) bin1Nodes_83 (Int.ofNat 223944) = true := by decide
def bin1Nodes_84 : List Int := [Int.ofNat 644, Int.ofNat 645, Int.ofNat 646, Int.ofNat 647, Int.ofNat 648, Int.ofNat 649, Int.ofNat 650, Int.ofNat 652, Int.ofNat 654]
theorem h_bin1_c84 : checkChunk bin1Data (Int.ofNat 644) (Int.ofNat 654) bin1Nodes_84 (Int.ofNat 687126) = true := by decide
def bin1Nodes_85 : List Int := [Int.ofNat 654, Int.ofNat 656, Int.ofNat 658, Int.ofNat 660, Int.ofNat 662, Int.ofNat 664, Int.ofNat 666, Int.ofNat 668, Int.ofNat 670]
theorem h_bin1_c85 : checkChunk bin1Data (Int.ofNat 654) (Int.ofNat 670) bin1Nodes_85 (Int.ofNat 2036248) = true := by decide
def bin1Nodes_86 : List Int := [Int.ofNat 670, Int.ofNat 672, Int.ofNat 674, Int.ofNat 675, Int.ofNat 676, Int.ofNat 677, Int.ofNat 678, Int.ofNat 679, Int.ofNat 680]
theorem h_bin1_c86 : checkChunk bin1Data (Int.ofNat 670) (Int.ofNat 680) bin1Nodes_86 (Int.ofNat 686264) = true := by decide
def bin1Nodes_87 : List Int := [Int.ofNat 680, Int.ofNat 681, Int.ofNat 682, Int.ofNat 683, Int.ofNat 684, Int.ofNat 685, Int.ofNat 686, Int.ofNat 687, Int.ofNat 688]
theorem h_bin1_c87 : checkChunk bin1Data (Int.ofNat 680) (Int.ofNat 688) bin1Nodes_87 (Int.ofNat 222127) = true := by decide
def bin1Nodes_88 : List Int := [Int.ofNat 688, Int.ofNat 689, Int.ofNat 690, Int.ofNat 691, Int.ofNat 692, Int.ofNat 693, Int.ofNat 694, Int.ofNat 695, Int.ofNat 696]
theorem h_bin1_c88 : checkChunk bin1Data (Int.ofNat 688) (Int.ofNat 696) bin1Nodes_88 (Int.ofNat 212771) = true := by decide
def bin1Nodes_89 : List Int := [Int.ofNat 696, Int.ofNat 697, Int.ofNat 698, Int.ofNat 699, Int.ofNat 700, Int.ofNat 701, Int.ofNat 702, Int.ofNat 703, Int.ofNat 704]
theorem h_bin1_c89 : checkChunk bin1Data (Int.ofNat 696) (Int.ofNat 704) bin1Nodes_89 (Int.ofNat 229223) = true := by decide
def bin1Nodes_90 : List Int := [Int.ofNat 704, Int.ofNat 706, Int.ofNat 708, Int.ofNat 710, Int.ofNat 712, Int.ofNat 714, Int.ofNat 716, Int.ofNat 718, Int.ofNat 720]
theorem h_bin1_c90 : checkChunk bin1Data (Int.ofNat 704) (Int.ofNat 720) bin1Nodes_90 (Int.ofNat 1977657) = true := by decide
def bin1Nodes_91 : List Int := [Int.ofNat 720, Int.ofNat 722, Int.ofNat 724, Int.ofNat 726, Int.ofNat 728, Int.ofNat 730, Int.ofNat 731, Int.ofNat 732, Int.ofNat 733]
theorem h_bin1_c91 : checkChunk bin1Data (Int.ofNat 720) (Int.ofNat 733) bin1Nodes_91 (Int.ofNat 1297998) = true := by decide
def bin1Nodes_92 : List Int := [Int.ofNat 733, Int.ofNat 734, Int.ofNat 735, Int.ofNat 736, Int.ofNat 737, Int.ofNat 738, Int.ofNat 739, Int.ofNat 740, Int.ofNat 741]
theorem h_bin1_c92 : checkChunk bin1Data (Int.ofNat 733) (Int.ofNat 741) bin1Nodes_92 (Int.ofNat 191728) = true := by decide
def bin1Nodes_93 : List Int := [Int.ofNat 741, Int.ofNat 742, Int.ofNat 743, Int.ofNat 744, Int.ofNat 745, Int.ofNat 746, Int.ofNat 747, Int.ofNat 748, Int.ofNat 749]
theorem h_bin1_c93 : checkChunk bin1Data (Int.ofNat 741) (Int.ofNat 749) bin1Nodes_93 (Int.ofNat 176813) = true := by decide
def bin1Nodes_94 : List Int := [Int.ofNat 749, Int.ofNat 750, Int.ofNat 751, Int.ofNat 752, Int.ofNat 753, Int.ofNat 754, Int.ofNat 755, Int.ofNat 756, Int.ofNat 757]
theorem h_bin1_c94 : checkChunk bin1Data (Int.ofNat 749) (Int.ofNat 757) bin1Nodes_94 (Int.ofNat 195845) = true := by decide
def bin1Nodes_95 : List Int := [Int.ofNat 757, Int.ofNat 758, Int.ofNat 760, Int.ofNat 762, Int.ofNat 764, Int.ofNat 766, Int.ofNat 768, Int.ofNat 770, Int.ofNat 772]
theorem h_bin1_c95 : checkChunk bin1Data (Int.ofNat 757) (Int.ofNat 772) bin1Nodes_95 (Int.ofNat 1736335) = true := by decide
def bin1Nodes_96 : List Int := [Int.ofNat 772, Int.ofNat 774, Int.ofNat 776, Int.ofNat 778, Int.ofNat 780, Int.ofNat 782, Int.ofNat 784, Int.ofNat 786, Int.ofNat 787]
theorem h_bin1_c96 : checkChunk bin1Data (Int.ofNat 772) (Int.ofNat 787) bin1Nodes_96 (Int.ofNat 1687919) = true := by decide
def bin1Nodes_97 : List Int := [Int.ofNat 787, Int.ofNat 788, Int.ofNat 789, Int.ofNat 790, Int.ofNat 791, Int.ofNat 792, Int.ofNat 793, Int.ofNat 794, Int.ofNat 795]
theorem h_bin1_c97 : checkChunk bin1Data (Int.ofNat 787) (Int.ofNat 795) bin1Nodes_97 (Int.ofNat 118985) = true := by decide
def bin1Nodes_98 : List Int := [Int.ofNat 795, Int.ofNat 796, Int.ofNat 797, Int.ofNat 798, Int.ofNat 799, Int.ofNat 800, Int.ofNat 801, Int.ofNat 802, Int.ofNat 803]
theorem h_bin1_c98 : checkChunk bin1Data (Int.ofNat 795) (Int.ofNat 803) bin1Nodes_98 (Int.ofNat 71959) = true := by decide
def bin1Nodes_99 : List Int := [Int.ofNat 803, Int.ofNat 804, Int.ofNat 805, Int.ofNat 806, Int.ofNat 807, Int.ofNat 808, Int.ofNat 809, Int.ofNat 810, Int.ofNat 811]
theorem h_bin1_c99 : checkChunk bin1Data (Int.ofNat 803) (Int.ofNat 811) bin1Nodes_99 (Int.ofNat 96001) = true := by decide
def bin1Nodes_100 : List Int := [Int.ofNat 811, Int.ofNat 812, Int.ofNat 813, Int.ofNat 814, Int.ofNat 815, Int.ofNat 816, Int.ofNat 818, Int.ofNat 820, Int.ofNat 822]
theorem h_bin1_c100 : checkChunk bin1Data (Int.ofNat 811) (Int.ofNat 822) bin1Nodes_100 (Int.ofNat 822826) = true := by decide
def bin1Nodes_101 : List Int := [Int.ofNat 822, Int.ofNat 824, Int.ofNat 826, Int.ofNat 828, Int.ofNat 830, Int.ofNat 832, Int.ofNat 834, Int.ofNat 836, Int.ofNat 838]
theorem h_bin1_c101 : checkChunk bin1Data (Int.ofNat 822) (Int.ofNat 838) bin1Nodes_101 (Int.ofNat 1932803) = true := by decide
def bin1Nodes_102 : List Int := [Int.ofNat 838, Int.ofNat 840, Int.ofNat 842, Int.ofNat 844, Int.ofNat 846, Int.ofNat 848, Int.ofNat 850, Int.ofNat 852, Int.ofNat 854]
theorem h_bin1_c102 : checkChunk bin1Data (Int.ofNat 838) (Int.ofNat 854) bin1Nodes_102 (Int.ofNat 1137955) = true := by decide
def bin1Nodes_103 : List Int := [Int.ofNat 854, Int.ofNat 856, Int.ofNat 858, Int.ofNat 860, Int.ofNat 862, Int.ofNat 864, Int.ofNat 866, Int.ofNat 868, Int.ofNat 870]
theorem h_bin1_c103 : checkChunk bin1Data (Int.ofNat 854) (Int.ofNat 870) bin1Nodes_103 (Int.ofNat 774157) = true := by decide
def bin1Nodes_104 : List Int := [Int.ofNat 870, Int.ofNat 872, Int.ofNat 874, Int.ofNat 876, Int.ofNat 878, Int.ofNat 880, Int.ofNat 882, Int.ofNat 884, Int.ofNat 886]
theorem h_bin1_c104 : checkChunk bin1Data (Int.ofNat 870) (Int.ofNat 886) bin1Nodes_104 (Int.ofNat 1839839) = true := by decide
def bin1Nodes_105 : List Int := [Int.ofNat 886, Int.ofNat 888, Int.ofNat 890, Int.ofNat 892, Int.ofNat 894, Int.ofNat 896, Int.ofNat 900, Int.ofNat 904, Int.ofNat 908]
theorem h_bin1_c105 : checkChunk bin1Data (Int.ofNat 886) (Int.ofNat 908) bin1Nodes_105 (Int.ofNat 181429) = true := by decide
def bin1Nodes_106 : List Int := [Int.ofNat 908, Int.ofNat 912, Int.ofNat 920, Int.ofNat 928, Int.ofNat 944, Int.ofNat 960, Int.ofNat 976, Int.ofNat 992, Int.ofNat 1024]
theorem h_bin1_c106 : checkChunk bin1Data (Int.ofNat 908) (Int.ofNat 1024) bin1Nodes_106 (Int.ofNat 0) = true := by decide

def bin1Group_0 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 1023, Int.negSucc 903, bin1Nodes_0, Int.ofNat 0),
  (Int.negSucc 903, Int.negSucc 883, bin1Nodes_1, Int.ofNat 230011),
  (Int.negSucc 883, Int.negSucc 868, bin1Nodes_2, Int.ofNat 1777217),
  (Int.negSucc 868, Int.negSucc 855, bin1Nodes_3, Int.ofNat 833816),
  (Int.negSucc 855, Int.negSucc 841, bin1Nodes_4, Int.ofNat 1033136),
  (Int.negSucc 841, Int.negSucc 825, bin1Nodes_5, Int.ofNat 1873526),
  (Int.negSucc 825, Int.negSucc 812, bin1Nodes_6, Int.ofNat 1316162),
  (Int.negSucc 812, Int.negSucc 804, bin1Nodes_7, Int.ofNat 200593),
  (Int.negSucc 804, Int.negSucc 796, bin1Nodes_8, Int.ofNat 182330),
  (Int.negSucc 796, Int.negSucc 788, bin1Nodes_9, Int.ofNat 193637),
  (Int.negSucc 788, Int.negSucc 775, bin1Nodes_10, Int.ofNat 1279953),
  (Int.negSucc 775, Int.negSucc 760, bin1Nodes_11, Int.ofNat 1735968),
  (Int.negSucc 760, Int.negSucc 752, bin1Nodes_12, Int.ofNat 234213),
  (Int.negSucc 752, Int.negSucc 744, bin1Nodes_13, Int.ofNat 225451),
  (Int.negSucc 744, Int.negSucc 736, bin1Nodes_14, Int.ofNat 225637),
  (Int.negSucc 736, Int.negSucc 728, bin1Nodes_15, Int.ofNat 233626),
  (Int.negSucc 728, Int.negSucc 713, bin1Nodes_16, Int.ofNat 1733720),
  (Int.negSucc 713, Int.negSucc 703, bin1Nodes_17, Int.ofNat 671039),
  (Int.negSucc 703, Int.negSucc 695, bin1Nodes_18, Int.ofNat 239693),
  (Int.negSucc 695, Int.negSucc 687, bin1Nodes_19, Int.ofNat 236277)
]
theorem h_bin1_g0_ok : ∀ c ∈ bin1Group_0, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c0
  · exact h_bin1_c1
  · exact h_bin1_c2
  · exact h_bin1_c3
  · exact h_bin1_c4
  · exact h_bin1_c5
  · exact h_bin1_c6
  · exact h_bin1_c7
  · exact h_bin1_c8
  · exact h_bin1_c9
  · exact h_bin1_c10
  · exact h_bin1_c11
  · exact h_bin1_c12
  · exact h_bin1_c13
  · exact h_bin1_c14
  · exact h_bin1_c15
  · exact h_bin1_c16
  · exact h_bin1_c17
  · exact h_bin1_c18
  · exact h_bin1_c19

def bin1Group_1 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 687, Int.negSucc 679, bin1Nodes_20, Int.ofNat 237425),
  (Int.negSucc 679, Int.negSucc 671, bin1Nodes_21, Int.ofNat 241924),
  (Int.negSucc 671, Int.negSucc 659, bin1Nodes_22, Int.ofNat 1097907),
  (Int.negSucc 659, Int.negSucc 650, bin1Nodes_23, Int.ofNat 458585),
  (Int.negSucc 650, Int.negSucc 642, bin1Nodes_24, Int.ofNat 241681),
  (Int.negSucc 642, Int.negSucc 634, bin1Nodes_25, Int.ofNat 238393),
  (Int.negSucc 634, Int.negSucc 626, bin1Nodes_26, Int.ofNat 238221),
  (Int.negSucc 626, Int.negSucc 618, bin1Nodes_27, Int.ofNat 241141),
  (Int.negSucc 618, Int.negSucc 610, bin1Nodes_28, Int.ofNat 244889),
  (Int.negSucc 610, Int.negSucc 598, bin1Nodes_29, Int.ofNat 1097945),
  (Int.negSucc 598, Int.negSucc 590, bin1Nodes_30, Int.ofNat 244267),
  (Int.negSucc 590, Int.negSucc 582, bin1Nodes_31, Int.ofNat 241358),
  (Int.negSucc 582, Int.negSucc 574, bin1Nodes_32, Int.ofNat 240243),
  (Int.negSucc 574, Int.negSucc 566, bin1Nodes_33, Int.ofNat 241845),
  (Int.negSucc 566, Int.negSucc 558, bin1Nodes_34, Int.ofNat 244934),
  (Int.negSucc 558, Int.negSucc 549, bin1Nodes_35, Int.ofNat 460048),
  (Int.negSucc 549, Int.negSucc 540, bin1Nodes_36, Int.ofNat 459134),
  (Int.negSucc 540, Int.negSucc 532, bin1Nodes_37, Int.ofNat 243387),
  (Int.negSucc 532, Int.negSucc 524, bin1Nodes_38, Int.ofNat 241253),
  (Int.negSucc 524, Int.negSucc 516, bin1Nodes_39, Int.ofNat 241857)
]
theorem h_bin1_g1_ok : ∀ c ∈ bin1Group_1, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c20
  · exact h_bin1_c21
  · exact h_bin1_c22
  · exact h_bin1_c23
  · exact h_bin1_c24
  · exact h_bin1_c25
  · exact h_bin1_c26
  · exact h_bin1_c27
  · exact h_bin1_c28
  · exact h_bin1_c29
  · exact h_bin1_c30
  · exact h_bin1_c31
  · exact h_bin1_c32
  · exact h_bin1_c33
  · exact h_bin1_c34
  · exact h_bin1_c35
  · exact h_bin1_c36
  · exact h_bin1_c37
  · exact h_bin1_c38
  · exact h_bin1_c39

def bin1Group_2 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 516, Int.negSucc 508, bin1Nodes_40, Int.ofNat 245189),
  (Int.negSucc 508, Int.negSucc 497, bin1Nodes_41, Int.ofNat 889008),
  (Int.negSucc 497, Int.negSucc 487, bin1Nodes_42, Int.ofNat 676303),
  (Int.negSucc 487, Int.negSucc 479, bin1Nodes_43, Int.ofNat 246036),
  (Int.negSucc 479, Int.negSucc 471, bin1Nodes_44, Int.ofNat 242561),
  (Int.negSucc 471, Int.negSucc 463, bin1Nodes_45, Int.ofNat 242387),
  (Int.negSucc 463, Int.negSucc 455, bin1Nodes_46, Int.ofNat 246345),
  (Int.negSucc 455, Int.negSucc 445, bin1Nodes_47, Int.ofNat 679510),
  (Int.negSucc 445, Int.negSucc 431, bin1Nodes_48, Int.ofNat 1535515),
  (Int.negSucc 431, Int.negSucc 423, bin1Nodes_49, Int.ofNat 246372),
  (Int.negSucc 423, Int.negSucc 415, bin1Nodes_50, Int.ofNat 242292),
  (Int.negSucc 415, Int.negSucc 407, bin1Nodes_51, Int.ofNat 245153),
  (Int.negSucc 407, Int.negSucc 399, bin1Nodes_52, Int.ofNat 254881),
  (Int.negSucc 399, Int.negSucc 383, bin1Nodes_53, Int.ofNat 1986943),
  (Int.negSucc 383, Int.negSucc 373, bin1Nodes_54, Int.ofNat 681843),
  (Int.negSucc 373, Int.negSucc 365, bin1Nodes_55, Int.ofNat 243286),
  (Int.negSucc 365, Int.negSucc 357, bin1Nodes_56, Int.ofNat 256441),
  (Int.negSucc 357, Int.negSucc 349, bin1Nodes_57, Int.ofNat 302069),
  (Int.negSucc 349, Int.negSucc 333, bin1Nodes_58, Int.ofNat 2211247),
  (Int.negSucc 333, Int.negSucc 321, bin1Nodes_59, Int.ofNat 1215723)
]
theorem h_bin1_g2_ok : ∀ c ∈ bin1Group_2, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c40
  · exact h_bin1_c41
  · exact h_bin1_c42
  · exact h_bin1_c43
  · exact h_bin1_c44
  · exact h_bin1_c45
  · exact h_bin1_c46
  · exact h_bin1_c47
  · exact h_bin1_c48
  · exact h_bin1_c49
  · exact h_bin1_c50
  · exact h_bin1_c51
  · exact h_bin1_c52
  · exact h_bin1_c53
  · exact h_bin1_c54
  · exact h_bin1_c55
  · exact h_bin1_c56
  · exact h_bin1_c57
  · exact h_bin1_c58
  · exact h_bin1_c59

def bin1Group_3 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 321, Int.negSucc 313, bin1Nodes_60, Int.ofNat 255650),
  (Int.negSucc 313, Int.negSucc 305, bin1Nodes_61, Int.ofNat 434167),
  (Int.negSucc 305, Int.negSucc 291, bin1Nodes_62, Int.ofNat 4566039),
  (Int.negSucc 291, Int.negSucc 223, bin1Nodes_63, Int.ofNat 607682913),
  (Int.negSucc 223, Int.negSucc 63, bin1Nodes_64, Int.ofNat 4923567684),
  (Int.negSucc 63, Int.negSucc 6, bin1Nodes_65, Int.ofNat 540430515),
  (Int.negSucc 6, Int.ofNat 7, bin1Nodes_66, Int.ofNat 759089),
  (Int.ofNat 7, Int.ofNat 96, bin1Nodes_67, Int.ofNat 4280297899),
  (Int.ofNat 96, Int.ofNat 448, bin1Nodes_68, Int.ofNat 57256864460),
  (Int.ofNat 448, Int.ofNat 514, bin1Nodes_69, Int.ofNat 1099902313),
  (Int.ofNat 514, Int.ofNat 526, bin1Nodes_70, Int.ofNat 3000949),
  (Int.ofNat 526, Int.ofNat 534, bin1Nodes_71, Int.ofNat 227724),
  (Int.ofNat 534, Int.ofNat 543, bin1Nodes_72, Int.ofNat 558663),
  (Int.ofNat 543, Int.ofNat 551, bin1Nodes_73, Int.ofNat 430639),
  (Int.ofNat 551, Int.ofNat 559, bin1Nodes_74, Int.ofNat 476960),
  (Int.ofNat 559, Int.ofNat 567, bin1Nodes_75, Int.ofNat 369601),
  (Int.ofNat 567, Int.ofNat 575, bin1Nodes_76, Int.ofNat 339286),
  (Int.ofNat 575, Int.ofNat 583, bin1Nodes_77, Int.ofNat 217847),
  (Int.ofNat 583, Int.ofNat 591, bin1Nodes_78, Int.ofNat 217349),
  (Int.ofNat 591, Int.ofNat 604, bin1Nodes_79, Int.ofNat 1403148)
]
theorem h_bin1_g3_ok : ∀ c ∈ bin1Group_3, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c60
  · exact h_bin1_c61
  · exact h_bin1_c62
  · exact h_bin1_c63
  · exact h_bin1_c64
  · exact h_bin1_c65
  · exact h_bin1_c66
  · exact h_bin1_c67
  · exact h_bin1_c68
  · exact h_bin1_c69
  · exact h_bin1_c70
  · exact h_bin1_c71
  · exact h_bin1_c72
  · exact h_bin1_c73
  · exact h_bin1_c74
  · exact h_bin1_c75
  · exact h_bin1_c76
  · exact h_bin1_c77
  · exact h_bin1_c78
  · exact h_bin1_c79

def bin1Group_4 : List (Int × Int × List Int × Int) := [
  (Int.ofNat 604, Int.ofNat 620, bin1Nodes_80, Int.ofNat 2124894),
  (Int.ofNat 620, Int.ofNat 628, bin1Nodes_81, Int.ofNat 263537),
  (Int.ofNat 628, Int.ofNat 636, bin1Nodes_82, Int.ofNat 224216),
  (Int.ofNat 636, Int.ofNat 644, bin1Nodes_83, Int.ofNat 223944),
  (Int.ofNat 644, Int.ofNat 654, bin1Nodes_84, Int.ofNat 687126),
  (Int.ofNat 654, Int.ofNat 670, bin1Nodes_85, Int.ofNat 2036248),
  (Int.ofNat 670, Int.ofNat 680, bin1Nodes_86, Int.ofNat 686264),
  (Int.ofNat 680, Int.ofNat 688, bin1Nodes_87, Int.ofNat 222127),
  (Int.ofNat 688, Int.ofNat 696, bin1Nodes_88, Int.ofNat 212771),
  (Int.ofNat 696, Int.ofNat 704, bin1Nodes_89, Int.ofNat 229223),
  (Int.ofNat 704, Int.ofNat 720, bin1Nodes_90, Int.ofNat 1977657),
  (Int.ofNat 720, Int.ofNat 733, bin1Nodes_91, Int.ofNat 1297998),
  (Int.ofNat 733, Int.ofNat 741, bin1Nodes_92, Int.ofNat 191728),
  (Int.ofNat 741, Int.ofNat 749, bin1Nodes_93, Int.ofNat 176813),
  (Int.ofNat 749, Int.ofNat 757, bin1Nodes_94, Int.ofNat 195845),
  (Int.ofNat 757, Int.ofNat 772, bin1Nodes_95, Int.ofNat 1736335),
  (Int.ofNat 772, Int.ofNat 787, bin1Nodes_96, Int.ofNat 1687919),
  (Int.ofNat 787, Int.ofNat 795, bin1Nodes_97, Int.ofNat 118985),
  (Int.ofNat 795, Int.ofNat 803, bin1Nodes_98, Int.ofNat 71959),
  (Int.ofNat 803, Int.ofNat 811, bin1Nodes_99, Int.ofNat 96001)
]
theorem h_bin1_g4_ok : ∀ c ∈ bin1Group_4, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c80
  · exact h_bin1_c81
  · exact h_bin1_c82
  · exact h_bin1_c83
  · exact h_bin1_c84
  · exact h_bin1_c85
  · exact h_bin1_c86
  · exact h_bin1_c87
  · exact h_bin1_c88
  · exact h_bin1_c89
  · exact h_bin1_c90
  · exact h_bin1_c91
  · exact h_bin1_c92
  · exact h_bin1_c93
  · exact h_bin1_c94
  · exact h_bin1_c95
  · exact h_bin1_c96
  · exact h_bin1_c97
  · exact h_bin1_c98
  · exact h_bin1_c99

def bin1Group_5 : List (Int × Int × List Int × Int) := [
  (Int.ofNat 811, Int.ofNat 822, bin1Nodes_100, Int.ofNat 822826),
  (Int.ofNat 822, Int.ofNat 838, bin1Nodes_101, Int.ofNat 1932803),
  (Int.ofNat 838, Int.ofNat 854, bin1Nodes_102, Int.ofNat 1137955),
  (Int.ofNat 854, Int.ofNat 870, bin1Nodes_103, Int.ofNat 774157),
  (Int.ofNat 870, Int.ofNat 886, bin1Nodes_104, Int.ofNat 1839839),
  (Int.ofNat 886, Int.ofNat 908, bin1Nodes_105, Int.ofNat 181429),
  (Int.ofNat 908, Int.ofNat 1024, bin1Nodes_106, Int.ofNat 0)
]
theorem h_bin1_g5_ok : ∀ c ∈ bin1Group_5, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c100
  · exact h_bin1_c101
  · exact h_bin1_c102
  · exact h_bin1_c103
  · exact h_bin1_c104
  · exact h_bin1_c105
  · exact h_bin1_c106

def bin1Chunks : List (Int × Int × List Int × Int) := bin1Group_0 ++ (bin1Group_1 ++ (bin1Group_2 ++ (bin1Group_3 ++ (bin1Group_4 ++ (bin1Group_5)))))

theorem h_bin1_chunks_ok : ∀ c ∈ bin1Chunks, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Chunks, List.mem_append] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5
  · exact h_bin1_g0_ok c h0
  · exact h_bin1_g1_ok c h1
  · exact h_bin1_g2_ok c h2
  · exact h_bin1_g3_ok c h3
  · exact h_bin1_g4_ok c h4
  · exact h_bin1_g5_ok c h5

theorem h_bin1_g0_chain : checkGroupChain (Int.negSucc 1023) (Int.negSucc 687) bin1Group_0 = true := by decide
theorem h_bin1_g0_sum : sumGroupBounds bin1Group_0 = Int.ofNat 14456005 := by decide
theorem h_bin1_g1_chain : checkGroupChain (Int.negSucc 687) (Int.negSucc 516) bin1Group_1 = true := by decide
theorem h_bin1_g1_sum : sumGroupBounds bin1Group_1 = Int.ofNat 7196437 := by decide
theorem h_bin1_g2_chain : checkGroupChain (Int.negSucc 516) (Int.negSucc 321) bin1Group_2 = true := by decide
theorem h_bin1_g2_sum : sumGroupBounds bin1Group_2 = Int.ofNat 12889104 := by decide
theorem h_bin1_g3_chain : checkGroupChain (Int.negSucc 321) (Int.ofNat 604) bin1Group_3 = true := by decide
theorem h_bin1_g3_sum : sumGroupBounds bin1Group_3 = Int.ofNat 68722002895 := by decide
theorem h_bin1_g4_chain : checkGroupChain (Int.ofNat 604) (Int.ofNat 811) bin1Group_4 = true := by decide
theorem h_bin1_g4_sum : sumGroupBounds bin1Group_4 = Int.ofNat 14461590 := by decide
theorem h_bin1_g5_chain : checkGroupChain (Int.ofNat 811) (Int.ofNat 1024) bin1Group_5 = true := by decide
theorem h_bin1_g5_sum : sumGroupBounds bin1Group_5 = Int.ofNat 6689009 := by decide

theorem h_bin1_chain : checkGroupChain (-2 * D2) (2 * D2) bin1Chunks = true := by
  unfold bin1Chunks
  refine checkGroupChain_append _ (Int.negSucc 687) _ _ _ h_bin1_g0_chain ?_
  refine checkGroupChain_append _ (Int.negSucc 516) _ _ _ h_bin1_g1_chain ?_
  refine checkGroupChain_append _ (Int.negSucc 321) _ _ _ h_bin1_g2_chain ?_
  refine checkGroupChain_append _ (Int.ofNat 604) _ _ _ h_bin1_g3_chain ?_
  refine checkGroupChain_append _ (Int.ofNat 811) _ _ _ h_bin1_g4_chain ?_
  exact h_bin1_g5_chain

theorem h_bin1_sum : sumGroupBounds bin1Chunks = bin1DenHi := by
  unfold bin1Chunks
  simp only [sumGroupBounds_append, h_bin1_g0_sum , h_bin1_g1_sum , h_bin1_g2_sum , h_bin1_g3_sum , h_bin1_g4_sum , h_bin1_g5_sum]
  decide

end Erdos36.Regime2Bin1Cert
