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
# Pure-Kernel Certificate for Regime II Bin 2
-/


open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin2Cert

def bin2GamSin : List (Nat × Int) := [
  (1, Int.ofNat 543350763),
  (2, Int.negSucc 3503270),
  (3, Int.ofNat 123523427),
  (4, Int.negSucc 7796120),
  (5, Int.ofNat 53491323),
  (6, Int.negSucc 6123775),
  (7, Int.ofNat 16639418),
  (8, Int.negSucc 62504),
  (9, Int.ofNat 5757877),
  (10, Int.ofNat 3079557),
  (11, Int.ofNat 1862169),
  (12, Int.ofNat 4081499),
  (13, Int.negSucc 107126)
]

def bin2Freqs : List FreqItem := [
  ⟨false, Int.ofNat 44055799, Int.ofNat 285652, Int.ofNat 0⟩,
  ⟨true, Int.ofNat 14, Int.ofNat 55293, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 11831975, Int.ofNat 34893852, Int.ofNat 301182966⟩,
  ⟨false, Int.ofNat 11988401, Int.ofNat 19931089, Int.ofNat 430650902⟩,
  ⟨false, Int.ofNat 48748589, Int.ofNat 3177, Int.negSucc 9408927879⟩,
  ⟨false, Int.ofNat 5418495, Int.ofNat 47265997, Int.ofNat 465565331⟩,
  ⟨false, Int.ofNat 5574922, Int.ofNat 88092442, Int.ofNat 520733015⟩,
  ⟨false, Int.ofNat 8859875, Int.ofNat 40725217, Int.negSucc 1223531588⟩,
  ⟨false, Int.ofNat 11988401, Int.ofNat 33964622, Int.ofNat 332270586⟩,
  ⟨false, Int.ofNat 18245455, Int.ofNat 31358024, Int.ofNat 132768400⟩,
  ⟨false, Int.ofNat 18401881, Int.ofNat 15771406, Int.ofNat 252693243⟩,
  ⟨false, Int.ofNat 24658934, Int.ofNat 5984986, Int.negSucc 268302046⟩,
  ⟨false, Int.ofNat 27474608, Int.ofNat 8524951, Int.negSucc 1667874007⟩,
  ⟨false, Int.ofNat 31072414, Int.ofNat 4326948, Int.negSucc 1063445498⟩,
  ⟨false, Int.ofNat 33731661, Int.ofNat 3474446, Int.negSucc 2267317448⟩,
  ⟨false, Int.ofNat 37329467, Int.ofNat 2008607, Int.negSucc 1262885735⟩,
  ⟨false, Int.ofNat 39832288, Int.ofNat 1312384, Int.negSucc 2584212533⟩,
  ⟨false, Int.ofNat 44212226, Int.ofNat 38359, Int.ofNat 11388157805⟩,
  ⟨false, Int.ofNat 5418495, Int.ofNat 94444563, Int.ofNat 578819551⟩,
  ⟨false, Int.ofNat 15116928, Int.ofNat 27239010, Int.negSucc 1376839645⟩,
  ⟨false, Int.ofNat 18401881, Int.ofNat 1300393, Int.ofNat 126346622⟩,
  ⟨false, Int.ofNat 21217555, Int.ofNat 17174332, Int.negSucc 1353024586⟩,
  ⟨false, Int.ofNat 24502508, Int.ofNat 1570310, Int.negSucc 132798195⟩,
  ⟨false, Int.ofNat 24658934, Int.ofNat 14696094, Int.negSucc 134151023⟩,
  ⟨false, Int.ofNat 30915987, Int.ofNat 4517020, Int.negSucc 485744801⟩,
  ⟨false, Int.ofNat 31072414, Int.ofNat 615659, Int.negSucc 536452797⟩,
  ⟨false, Int.ofNat 37329467, Int.ofNat 937839, Int.negSucc 2300863389⟩,
  ⟨false, Int.ofNat 37485893, Int.ofNat 519737, Int.negSucc 3346694983⟩,
  ⟨false, Int.ofNat 43273668, Int.ofNat 341759, Int.negSucc 4615603956⟩,
  ⟨false, Int.ofNat 45932915, Int.ofNat 229445, Int.negSucc 4303649309⟩,
  ⟨false, Int.ofNat 48435737, Int.ofNat 26066, Int.negSucc 7973709554⟩,
  ⟨false, Int.ofNat 50000000, Int.ofNat 554, Int.negSucc 182392329339⟩
]

def bin2Data : BinData where
  muLoNum := Int.ofNat 121
  muLoDen := Int.ofNat 3125
  muHiNum := Int.ofNat 11
  muHiDen := Int.ofNat 50
  c0Num := Int.ofNat 552732380
  c1Num := Int.ofNat 253715556
  c2Num := Int.negSucc 260062272
  gamSin := bin2GamSin
  freqs := bin2Freqs
  b2Int := Int.ofNat 236

def bin2NumLo : Int := Int.ofNat 26952134188
def bin2DenHi : Int := Int.ofNat 70517619545

theorem h_bin2_b2 : checkB2 bin2Data = true := by decide
theorem h_bin2_numLo : checkNumLo bin2Data bin2NumLo = true := by decide
theorem h_bin2_ratio : 0 < bin2DenHi ∧ 38058 * bin2DenHi ≤ 100000 * bin2NumLo := by decide

def bin2Nodes_0 : List Int := [Int.negSucc 1023, Int.negSucc 991, Int.negSucc 975, Int.negSucc 959, Int.negSucc 943, Int.negSucc 927, Int.negSucc 919, Int.negSucc 911, Int.negSucc 903]
theorem h_bin2_c0 : checkChunk bin2Data (Int.negSucc 1023) (Int.negSucc 903) bin2Nodes_0 (Int.ofNat 106242404) = true := by decide
def bin2Nodes_1 : List Int := [Int.negSucc 903, Int.negSucc 895, Int.negSucc 879, Int.negSucc 871, Int.negSucc 863, Int.negSucc 855, Int.negSucc 847, Int.negSucc 839, Int.negSucc 831]
theorem h_bin2_c1 : checkChunk bin2Data (Int.negSucc 903) (Int.negSucc 831) bin2Nodes_1 (Int.ofNat 113196087) = true := by decide
def bin2Nodes_2 : List Int := [Int.negSucc 831, Int.negSucc 823, Int.negSucc 815, Int.negSucc 807, Int.negSucc 799, Int.negSucc 791, Int.negSucc 783, Int.negSucc 775, Int.negSucc 767]
theorem h_bin2_c2 : checkChunk bin2Data (Int.negSucc 831) (Int.negSucc 767) bin2Nodes_2 (Int.ofNat 61585181) = true := by decide
def bin2Nodes_3 : List Int := [Int.negSucc 767, Int.negSucc 759, Int.negSucc 751, Int.negSucc 743, Int.negSucc 735, Int.negSucc 727, Int.negSucc 719, Int.negSucc 711, Int.negSucc 703]
theorem h_bin2_c3 : checkChunk bin2Data (Int.negSucc 767) (Int.negSucc 703) bin2Nodes_3 (Int.ofNat 61716883) = true := by decide
def bin2Nodes_4 : List Int := [Int.negSucc 703, Int.negSucc 695, Int.negSucc 687, Int.negSucc 679, Int.negSucc 671, Int.negSucc 663, Int.negSucc 655, Int.negSucc 647, Int.negSucc 639]
theorem h_bin2_c4 : checkChunk bin2Data (Int.negSucc 703) (Int.negSucc 639) bin2Nodes_4 (Int.ofNat 61754006) = true := by decide
def bin2Nodes_5 : List Int := [Int.negSucc 639, Int.negSucc 631, Int.negSucc 623, Int.negSucc 615, Int.negSucc 607, Int.negSucc 599, Int.negSucc 591, Int.negSucc 583, Int.negSucc 575]
theorem h_bin2_c5 : checkChunk bin2Data (Int.negSucc 639) (Int.negSucc 575) bin2Nodes_5 (Int.ofNat 61775215) = true := by decide
def bin2Nodes_6 : List Int := [Int.negSucc 575, Int.negSucc 567, Int.negSucc 559, Int.negSucc 551, Int.negSucc 543, Int.negSucc 535, Int.negSucc 527, Int.negSucc 519, Int.negSucc 511]
theorem h_bin2_c6 : checkChunk bin2Data (Int.negSucc 575) (Int.negSucc 511) bin2Nodes_6 (Int.ofNat 61765896) = true := by decide
def bin2Nodes_7 : List Int := [Int.negSucc 511, Int.negSucc 503, Int.negSucc 495, Int.negSucc 487, Int.negSucc 479, Int.negSucc 471, Int.negSucc 463, Int.negSucc 455, Int.negSucc 447]
theorem h_bin2_c7 : checkChunk bin2Data (Int.negSucc 511) (Int.negSucc 447) bin2Nodes_7 (Int.ofNat 61789749) = true := by decide
def bin2Nodes_8 : List Int := [Int.negSucc 447, Int.negSucc 439, Int.negSucc 431, Int.negSucc 423, Int.negSucc 415, Int.negSucc 407, Int.negSucc 399, Int.negSucc 391, Int.negSucc 383]
theorem h_bin2_c8 : checkChunk bin2Data (Int.negSucc 447) (Int.negSucc 383) bin2Nodes_8 (Int.ofNat 61854468) = true := by decide
def bin2Nodes_9 : List Int := [Int.negSucc 383, Int.negSucc 375, Int.negSucc 367, Int.negSucc 359, Int.negSucc 351, Int.negSucc 343, Int.negSucc 335, Int.negSucc 327, Int.negSucc 319]
theorem h_bin2_c9 : checkChunk bin2Data (Int.negSucc 383) (Int.negSucc 319) bin2Nodes_9 (Int.ofNat 61950542) = true := by decide
def bin2Nodes_10 : List Int := [Int.negSucc 319, Int.negSucc 311, Int.negSucc 303, Int.negSucc 295, Int.negSucc 287, Int.negSucc 279, Int.negSucc 271, Int.negSucc 263, Int.negSucc 255]
theorem h_bin2_c10 : checkChunk bin2Data (Int.negSucc 319) (Int.negSucc 255) bin2Nodes_10 (Int.ofNat 62092738) = true := by decide
def bin2Nodes_11 : List Int := [Int.negSucc 255, Int.negSucc 247, Int.negSucc 239, Int.negSucc 231, Int.negSucc 223, Int.negSucc 215, Int.negSucc 207, Int.negSucc 199, Int.negSucc 191]
theorem h_bin2_c11 : checkChunk bin2Data (Int.negSucc 255) (Int.negSucc 191) bin2Nodes_11 (Int.ofNat 62517294) = true := by decide
def bin2Nodes_12 : List Int := [Int.negSucc 191, Int.negSucc 183, Int.negSucc 175, Int.negSucc 167, Int.negSucc 159, Int.negSucc 151, Int.negSucc 143, Int.negSucc 135, Int.negSucc 127]
theorem h_bin2_c12 : checkChunk bin2Data (Int.negSucc 191) (Int.negSucc 127) bin2Nodes_12 (Int.ofNat 63847290) = true := by decide
def bin2Nodes_13 : List Int := [Int.negSucc 127, Int.negSucc 111, Int.negSucc 95, Int.negSucc 87, Int.negSucc 79, Int.negSucc 71, Int.negSucc 63, Int.negSucc 47, Int.negSucc 31]
theorem h_bin2_c13 : checkChunk bin2Data (Int.negSucc 127) (Int.negSucc 31) bin2Nodes_13 (Int.ofNat 309441625) = true := by decide
def bin2Nodes_14 : List Int := [Int.negSucc 31, Int.negSucc 23, Int.negSucc 15, Int.negSucc 7, Int.ofNat 0, Int.ofNat 16, Int.ofNat 32, Int.ofNat 64, Int.ofNat 128]
theorem h_bin2_c14 : checkChunk bin2Data (Int.negSucc 31) (Int.ofNat 128) bin2Nodes_14 (Int.ofNat 13023092618) = true := by decide
def bin2Nodes_15 : List Int := [Int.ofNat 128, Int.ofNat 192, Int.ofNat 256, Int.ofNat 320, Int.ofNat 384, Int.ofNat 448, Int.ofNat 480, Int.ofNat 512, Int.ofNat 528]
theorem h_bin2_c15 : checkChunk bin2Data (Int.ofNat 128) (Int.ofNat 528) bin2Nodes_15 (Int.ofNat 55628310494) = true := by decide
def bin2Nodes_16 : List Int := [Int.ofNat 528, Int.ofNat 536, Int.ofNat 544, Int.ofNat 552, Int.ofNat 560, Int.ofNat 568, Int.ofNat 576, Int.ofNat 592, Int.ofNat 600]
theorem h_bin2_c16 : checkChunk bin2Data (Int.ofNat 528) (Int.ofNat 600) bin2Nodes_16 (Int.ofNat 157104010) = true := by decide
def bin2Nodes_17 : List Int := [Int.ofNat 600, Int.ofNat 608, Int.ofNat 616, Int.ofNat 624, Int.ofNat 632, Int.ofNat 640, Int.ofNat 648, Int.ofNat 656, Int.ofNat 664]
theorem h_bin2_c17 : checkChunk bin2Data (Int.ofNat 600) (Int.ofNat 664) bin2Nodes_17 (Int.ofNat 62439924) = true := by decide
def bin2Nodes_18 : List Int := [Int.ofNat 664, Int.ofNat 672, Int.ofNat 680, Int.ofNat 688, Int.ofNat 696, Int.ofNat 704, Int.ofNat 712, Int.ofNat 720, Int.ofNat 728]
theorem h_bin2_c18 : checkChunk bin2Data (Int.ofNat 664) (Int.ofNat 728) bin2Nodes_18 (Int.ofNat 61945542) = true := by decide
def bin2Nodes_19 : List Int := [Int.ofNat 728, Int.ofNat 736, Int.ofNat 744, Int.ofNat 752, Int.ofNat 760, Int.ofNat 768, Int.ofNat 776, Int.ofNat 784, Int.ofNat 792]
theorem h_bin2_c19 : checkChunk bin2Data (Int.ofNat 728) (Int.ofNat 792) bin2Nodes_19 (Int.ofNat 61706595) = true := by decide
def bin2Nodes_20 : List Int := [Int.ofNat 792, Int.ofNat 800, Int.ofNat 808, Int.ofNat 816, Int.ofNat 824, Int.ofNat 832, Int.ofNat 840, Int.ofNat 848, Int.ofNat 856]
theorem h_bin2_c20 : checkChunk bin2Data (Int.ofNat 792) (Int.ofNat 856) bin2Nodes_20 (Int.ofNat 61447876) = true := by decide
def bin2Nodes_21 : List Int := [Int.ofNat 856, Int.ofNat 864, Int.ofNat 872, Int.ofNat 880, Int.ofNat 888, Int.ofNat 896, Int.ofNat 904, Int.ofNat 912, Int.ofNat 920]
theorem h_bin2_c21 : checkChunk bin2Data (Int.ofNat 856) (Int.ofNat 920) bin2Nodes_21 (Int.ofNat 60826514) = true := by decide
def bin2Nodes_22 : List Int := [Int.ofNat 920, Int.ofNat 928, Int.ofNat 944, Int.ofNat 952, Int.ofNat 960, Int.ofNat 968, Int.ofNat 976, Int.ofNat 992, Int.ofNat 1008]
theorem h_bin2_c22 : checkChunk bin2Data (Int.ofNat 920) (Int.ofNat 1008) bin2Nodes_22 (Int.ofNat 185898464) = true := by decide
def bin2Nodes_23 : List Int := [Int.ofNat 1008, Int.ofNat 1024]
theorem h_bin2_c23 : checkChunk bin2Data (Int.ofNat 1008) (Int.ofNat 1024) bin2Nodes_23 (Int.ofNat 3318130) = true := by decide

def bin2Group_0 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 1023, Int.negSucc 903, bin2Nodes_0, Int.ofNat 106242404),
  (Int.negSucc 903, Int.negSucc 831, bin2Nodes_1, Int.ofNat 113196087),
  (Int.negSucc 831, Int.negSucc 767, bin2Nodes_2, Int.ofNat 61585181),
  (Int.negSucc 767, Int.negSucc 703, bin2Nodes_3, Int.ofNat 61716883),
  (Int.negSucc 703, Int.negSucc 639, bin2Nodes_4, Int.ofNat 61754006),
  (Int.negSucc 639, Int.negSucc 575, bin2Nodes_5, Int.ofNat 61775215),
  (Int.negSucc 575, Int.negSucc 511, bin2Nodes_6, Int.ofNat 61765896),
  (Int.negSucc 511, Int.negSucc 447, bin2Nodes_7, Int.ofNat 61789749),
  (Int.negSucc 447, Int.negSucc 383, bin2Nodes_8, Int.ofNat 61854468),
  (Int.negSucc 383, Int.negSucc 319, bin2Nodes_9, Int.ofNat 61950542),
  (Int.negSucc 319, Int.negSucc 255, bin2Nodes_10, Int.ofNat 62092738),
  (Int.negSucc 255, Int.negSucc 191, bin2Nodes_11, Int.ofNat 62517294),
  (Int.negSucc 191, Int.negSucc 127, bin2Nodes_12, Int.ofNat 63847290),
  (Int.negSucc 127, Int.negSucc 31, bin2Nodes_13, Int.ofNat 309441625),
  (Int.negSucc 31, Int.ofNat 128, bin2Nodes_14, Int.ofNat 13023092618),
  (Int.ofNat 128, Int.ofNat 528, bin2Nodes_15, Int.ofNat 55628310494),
  (Int.ofNat 528, Int.ofNat 600, bin2Nodes_16, Int.ofNat 157104010),
  (Int.ofNat 600, Int.ofNat 664, bin2Nodes_17, Int.ofNat 62439924),
  (Int.ofNat 664, Int.ofNat 728, bin2Nodes_18, Int.ofNat 61945542),
  (Int.ofNat 728, Int.ofNat 792, bin2Nodes_19, Int.ofNat 61706595)
]
theorem h_bin2_g0_ok : ∀ c ∈ bin2Group_0, checkChunk bin2Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin2Group_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin2_c0
  · exact h_bin2_c1
  · exact h_bin2_c2
  · exact h_bin2_c3
  · exact h_bin2_c4
  · exact h_bin2_c5
  · exact h_bin2_c6
  · exact h_bin2_c7
  · exact h_bin2_c8
  · exact h_bin2_c9
  · exact h_bin2_c10
  · exact h_bin2_c11
  · exact h_bin2_c12
  · exact h_bin2_c13
  · exact h_bin2_c14
  · exact h_bin2_c15
  · exact h_bin2_c16
  · exact h_bin2_c17
  · exact h_bin2_c18
  · exact h_bin2_c19

def bin2Group_1 : List (Int × Int × List Int × Int) := [
  (Int.ofNat 792, Int.ofNat 856, bin2Nodes_20, Int.ofNat 61447876),
  (Int.ofNat 856, Int.ofNat 920, bin2Nodes_21, Int.ofNat 60826514),
  (Int.ofNat 920, Int.ofNat 1008, bin2Nodes_22, Int.ofNat 185898464),
  (Int.ofNat 1008, Int.ofNat 1024, bin2Nodes_23, Int.ofNat 3318130)
]
theorem h_bin2_g1_ok : ∀ c ∈ bin2Group_1, checkChunk bin2Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin2Group_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h_bin2_c20
  · exact h_bin2_c21
  · exact h_bin2_c22
  · exact h_bin2_c23

def bin2Chunks : List (Int × Int × List Int × Int) := bin2Group_0 ++ (bin2Group_1)

theorem h_bin2_chunks_ok : ∀ c ∈ bin2Chunks, checkChunk bin2Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin2Chunks, List.mem_append] at hc
  rcases hc with h0 | h1
  · exact h_bin2_g0_ok c h0
  · exact h_bin2_g1_ok c h1

theorem h_bin2_g0_chain : checkGroupChain (Int.negSucc 1023) (Int.ofNat 792) bin2Group_0 = true := by decide
theorem h_bin2_g0_sum : sumGroupBounds bin2Group_0 = Int.ofNat 70206128561 := by decide
theorem h_bin2_g1_chain : checkGroupChain (Int.ofNat 792) (Int.ofNat 1024) bin2Group_1 = true := by decide
theorem h_bin2_g1_sum : sumGroupBounds bin2Group_1 = Int.ofNat 311490984 := by decide

theorem h_bin2_chain : checkGroupChain (-2 * D2) (2 * D2) bin2Chunks = true := by
  unfold bin2Chunks
  refine checkGroupChain_append _ (Int.ofNat 792) _ _ _ h_bin2_g0_chain ?_
  exact h_bin2_g1_chain

theorem h_bin2_sum : sumGroupBounds bin2Chunks = bin2DenHi := by
  unfold bin2Chunks
  simp only [sumGroupBounds_append, h_bin2_g0_sum , h_bin2_g1_sum]
  decide

end Erdos36.Regime2Bin2Cert
