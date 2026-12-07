import Conjectures.QuadraticPrimes.LpfBaseline.LpfNumericalCertificate
import Conjectures.QuadraticPrimes.LpfBaseline.LpfAnalyticRemainder

namespace Conjectures.QuadraticPrimes.LpfBaselineDensity

private def recursiveGridTable : List ℕ :=
  [
    705670681976, 710167116270, 714597492093, 718943573863, 723212782332, 727407706731, 731527226144, 735570245395,
    739535013481, 743413983746, 747207837240, 750945740498, 754637266305, 758158441235, 761692360914, 765067125858,
    768434485284, 771760794744, 774835307775, 778005532847, 780951423161, 784059107973, 786871801476, 789592999949,
    792348526962, 795024894605, 797487038529, 800058330213, 802328365901, 804653646656, 807050613133, 809036880443,
    811108533848, 813272341593, 815158338399, 817037195443, 818827687150, 820251654946, 821990607619, 823634806450,
    824852894658, 826319386855, 827455844423, 828628977958, 829843627285, 830821357691, 831734529462, 832642513707,
    833045877932, 834115099326, 834772610333, 834863458109, 835451319631, 836200066711, 836143984429, 836135953622,
    836400306965, 836558745183, 836426866613, 836570687295, 836648273467, 835540328727, 835248972436, 834677823071,
    834104992284, 833908545146, 832828835662, 831832666118, 830912365016, 829925965447, 829322299107, 827700834320,
    826665271237, 825231043972, 824038810705, 821917839636, 820221456298, 818943732525, 817264927748, 814685932226,
    812532084227, 811134535130, 810011514771, 806320292713, 804582867104, 802742109459, 800563865323, 797908725192,
    796398204291, 795078754391, 791756999521, 789697929328, 787545838954, 786458144691, 783265191659, 780645966399,
    779320590843, 777683709081, 773986475976, 772564397688, 770855824057, 767542959108, 765187166778, 763664280597,
    761387072461, 758656591080, 755826581062, 754154133005, 751612403198, 748706338408, 746878430344, 744615505226,
    742366171022, 739411536237, 737458225249, 734997738188, 731683107643, 729681425779, 727001354437, 724968749564,
    722676884665, 718956747929, 716974812693, 714074452747, 711968578260, 708460598492, 706392708831, 703842835350,
    701655160689, 697514642086, 695315607872, 693041105721, 688694418481, 686922952430, 684036028217, 681263785445,
    677631691034, 675291904483, 672210264023, 670434350311, 666095379359, 664787200127, 659731219030, 658471864365,
    655654084396, 652552066176, 648364649594, 645272701115, 643316681379, 638400462786, 636422802348, 632554039141,
    631157834510, 626398119917, 623652744246, 622161953049, 617897109080, 615531066520, 611165713171, 609688735347,
    604476013947, 602937338379, 598189281501, 595896004791, 590974745667, 589352553130, 583692780888, 580135882229,
    574156008041, 571046121874, 565645907905, 563778107835, 557347151399, 554102313496, 551445670280, 546151557489,
    542579531289, 537241533197, 534309570620, 528526836835, 524892269991, 518040661064, 515673832050, 513251706103,
    505560281240, 502997129054, 496164530337, 492720761334, 485648263568, 482850387053, 479157691832, 472291818036,
    469294976656, 461394153493, 456628900781, 445031578525, 440745905021, 436353590743, 427195775320, 423602226962,
    412864322211, 409022123876, 404186612732, 394633097083, 389492317824, 380662141077, 375417320586, 369883396690,
    358978236339, 353724785320, 341453362700, 335942712495, 330484059329, 320008325817, 313460850637, 301021717114,
    294964369286, 288686918122, 275430717882, 268837871526, 256853737946, 249734148277, 239562873311, 223191717832,
    215566113524, 205759826311, 190633410641, 180694921784, 165998282231, 155531823084, 146843141370, 129995971262,
    120652815008, 110223583594, 92473831235, 82579693169, 72120634097, 55654971917, 44906017749, 33833940443,
    13387377662, 997340620, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  ]

/- Exact cell values for indices 172 through 255 and assembly of the full table. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_172 : recursiveGridCellSaving 172 = 557347151399 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_173 : recursiveGridCellSaving 173 = 554102313496 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_174 : recursiveGridCellSaving 174 = 551445670280 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_175 : recursiveGridCellSaving 175 = 546151557489 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_176 : recursiveGridCellSaving 176 = 542579531289 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_177 : recursiveGridCellSaving 177 = 537241533197 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_178 : recursiveGridCellSaving 178 = 534309570620 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_179 : recursiveGridCellSaving 179 = 528526836835 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_180 : recursiveGridCellSaving 180 = 524892269991 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_181 : recursiveGridCellSaving 181 = 518040661064 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_182 : recursiveGridCellSaving 182 = 515673832050 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_183 : recursiveGridCellSaving 183 = 513251706103 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_184 : recursiveGridCellSaving 184 = 505560281240 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_185 : recursiveGridCellSaving 185 = 502997129054 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_186 : recursiveGridCellSaving 186 = 496164530337 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_187 : recursiveGridCellSaving 187 = 492720761334 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_188 : recursiveGridCellSaving 188 = 485648263568 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_189 : recursiveGridCellSaving 189 = 482850387053 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_190 : recursiveGridCellSaving 190 = 479157691832 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_191 : recursiveGridCellSaving 191 = 472291818036 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_192 : recursiveGridCellSaving 192 = 469294976656 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_193 : recursiveGridCellSaving 193 = 461394153493 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_194 : recursiveGridCellSaving 194 = 456628900781 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_195 : recursiveGridCellSaving 195 = 445031578525 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_196 : recursiveGridCellSaving 196 = 440745905021 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_197 : recursiveGridCellSaving 197 = 436353590743 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_198 : recursiveGridCellSaving 198 = 427195775320 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_199 : recursiveGridCellSaving 199 = 423602226962 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_200 : recursiveGridCellSaving 200 = 412864322211 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_201 : recursiveGridCellSaving 201 = 409022123876 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_202 : recursiveGridCellSaving 202 = 404186612732 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_203 : recursiveGridCellSaving 203 = 394633097083 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_204 : recursiveGridCellSaving 204 = 389492317824 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_205 : recursiveGridCellSaving 205 = 380662141077 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_206 : recursiveGridCellSaving 206 = 375417320586 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_207 : recursiveGridCellSaving 207 = 369883396690 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_208 : recursiveGridCellSaving 208 = 358978236339 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_209 : recursiveGridCellSaving 209 = 353724785320 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_210 : recursiveGridCellSaving 210 = 341453362700 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_211 : recursiveGridCellSaving 211 = 335942712495 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_212 : recursiveGridCellSaving 212 = 330484059329 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_213 : recursiveGridCellSaving 213 = 320008325817 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_214 : recursiveGridCellSaving 214 = 313460850637 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_215 : recursiveGridCellSaving 215 = 301021717114 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_216 : recursiveGridCellSaving 216 = 294964369286 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_217 : recursiveGridCellSaving 217 = 288686918122 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_218 : recursiveGridCellSaving 218 = 275430717882 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_219 : recursiveGridCellSaving 219 = 268837871526 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_220 : recursiveGridCellSaving 220 = 256853737946 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_221 : recursiveGridCellSaving 221 = 249734148277 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_222 : recursiveGridCellSaving 222 = 239562873311 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_223 : recursiveGridCellSaving 223 = 223191717832 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_224 : recursiveGridCellSaving 224 = 215566113524 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_225 : recursiveGridCellSaving 225 = 205759826311 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_226 : recursiveGridCellSaving 226 = 190633410641 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_227 : recursiveGridCellSaving 227 = 180694921784 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_228 : recursiveGridCellSaving 228 = 165998282231 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_229 : recursiveGridCellSaving 229 = 155531823084 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_230 : recursiveGridCellSaving 230 = 146843141370 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_231 : recursiveGridCellSaving 231 = 129995971262 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_232 : recursiveGridCellSaving 232 = 120652815008 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_233 : recursiveGridCellSaving 233 = 110223583594 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_234 : recursiveGridCellSaving 234 = 92473831235 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_235 : recursiveGridCellSaving 235 = 82579693169 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_236 : recursiveGridCellSaving 236 = 72120634097 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_237 : recursiveGridCellSaving 237 = 55654971917 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_238 : recursiveGridCellSaving 238 = 44906017749 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_239 : recursiveGridCellSaving 239 = 33833940443 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_240 : recursiveGridCellSaving 240 = 13387377662 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_241 : recursiveGridCellSaving 241 = 997340620 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_242 : recursiveGridCellSaving 242 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_243 : recursiveGridCellSaving 243 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_244 : recursiveGridCellSaving 244 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_245 : recursiveGridCellSaving 245 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_246 : recursiveGridCellSaving 246 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_247 : recursiveGridCellSaving 247 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_248 : recursiveGridCellSaving 248 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_249 : recursiveGridCellSaving 249 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_250 : recursiveGridCellSaving 250 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_251 : recursiveGridCellSaving 251 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_252 : recursiveGridCellSaving 252 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_253 : recursiveGridCellSaving 253 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_254 : recursiveGridCellSaving 254 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem recursive_grid_value_255 : recursiveGridCellSaving 255 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem recursive_grid_table_verified :
    (List.range 256).map recursiveGridCellSaving = recursiveGridTable := by
  have hind : List.range 256 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
    64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
    128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
    160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
    176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
    192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
    208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
    224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239,
    240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] := by decide +kernel
  rw [hind, recursiveGridTable]
  simp only [List.map_cons, List.map_nil,
    recursive_grid_value_0, recursive_grid_value_1, recursive_grid_value_2, recursive_grid_value_3, recursive_grid_value_4,
    recursive_grid_value_5, recursive_grid_value_6, recursive_grid_value_7, recursive_grid_value_8, recursive_grid_value_9,
    recursive_grid_value_10, recursive_grid_value_11, recursive_grid_value_12, recursive_grid_value_13, recursive_grid_value_14,
    recursive_grid_value_15, recursive_grid_value_16, recursive_grid_value_17, recursive_grid_value_18, recursive_grid_value_19,
    recursive_grid_value_20, recursive_grid_value_21, recursive_grid_value_22, recursive_grid_value_23, recursive_grid_value_24,
    recursive_grid_value_25, recursive_grid_value_26, recursive_grid_value_27, recursive_grid_value_28, recursive_grid_value_29,
    recursive_grid_value_30, recursive_grid_value_31, recursive_grid_value_32, recursive_grid_value_33, recursive_grid_value_34,
    recursive_grid_value_35, recursive_grid_value_36, recursive_grid_value_37, recursive_grid_value_38, recursive_grid_value_39,
    recursive_grid_value_40, recursive_grid_value_41, recursive_grid_value_42, recursive_grid_value_43, recursive_grid_value_44,
    recursive_grid_value_45, recursive_grid_value_46, recursive_grid_value_47, recursive_grid_value_48, recursive_grid_value_49,
    recursive_grid_value_50, recursive_grid_value_51, recursive_grid_value_52, recursive_grid_value_53, recursive_grid_value_54,
    recursive_grid_value_55, recursive_grid_value_56, recursive_grid_value_57, recursive_grid_value_58, recursive_grid_value_59,
    recursive_grid_value_60, recursive_grid_value_61, recursive_grid_value_62, recursive_grid_value_63, recursive_grid_value_64,
    recursive_grid_value_65, recursive_grid_value_66, recursive_grid_value_67, recursive_grid_value_68, recursive_grid_value_69,
    recursive_grid_value_70, recursive_grid_value_71, recursive_grid_value_72, recursive_grid_value_73, recursive_grid_value_74,
    recursive_grid_value_75, recursive_grid_value_76, recursive_grid_value_77, recursive_grid_value_78, recursive_grid_value_79,
    recursive_grid_value_80, recursive_grid_value_81, recursive_grid_value_82, recursive_grid_value_83, recursive_grid_value_84,
    recursive_grid_value_85, recursive_grid_value_86, recursive_grid_value_87, recursive_grid_value_88, recursive_grid_value_89,
    recursive_grid_value_90, recursive_grid_value_91, recursive_grid_value_92, recursive_grid_value_93, recursive_grid_value_94,
    recursive_grid_value_95, recursive_grid_value_96, recursive_grid_value_97, recursive_grid_value_98, recursive_grid_value_99,
    recursive_grid_value_100, recursive_grid_value_101, recursive_grid_value_102, recursive_grid_value_103, recursive_grid_value_104,
    recursive_grid_value_105, recursive_grid_value_106, recursive_grid_value_107, recursive_grid_value_108, recursive_grid_value_109,
    recursive_grid_value_110, recursive_grid_value_111, recursive_grid_value_112, recursive_grid_value_113, recursive_grid_value_114,
    recursive_grid_value_115, recursive_grid_value_116, recursive_grid_value_117, recursive_grid_value_118, recursive_grid_value_119,
    recursive_grid_value_120, recursive_grid_value_121, recursive_grid_value_122, recursive_grid_value_123, recursive_grid_value_124,
    recursive_grid_value_125, recursive_grid_value_126, recursive_grid_value_127, recursive_grid_value_128, recursive_grid_value_129,
    recursive_grid_value_130, recursive_grid_value_131, recursive_grid_value_132, recursive_grid_value_133, recursive_grid_value_134,
    recursive_grid_value_135, recursive_grid_value_136, recursive_grid_value_137, recursive_grid_value_138, recursive_grid_value_139,
    recursive_grid_value_140, recursive_grid_value_141, recursive_grid_value_142, recursive_grid_value_143, recursive_grid_value_144,
    recursive_grid_value_145, recursive_grid_value_146, recursive_grid_value_147, recursive_grid_value_148, recursive_grid_value_149,
    recursive_grid_value_150, recursive_grid_value_151, recursive_grid_value_152, recursive_grid_value_153, recursive_grid_value_154,
    recursive_grid_value_155, recursive_grid_value_156, recursive_grid_value_157, recursive_grid_value_158, recursive_grid_value_159,
    recursive_grid_value_160, recursive_grid_value_161, recursive_grid_value_162, recursive_grid_value_163, recursive_grid_value_164,
    recursive_grid_value_165, recursive_grid_value_166, recursive_grid_value_167, recursive_grid_value_168, recursive_grid_value_169,
    recursive_grid_value_170, recursive_grid_value_171, recursive_grid_value_172, recursive_grid_value_173, recursive_grid_value_174,
    recursive_grid_value_175, recursive_grid_value_176, recursive_grid_value_177, recursive_grid_value_178, recursive_grid_value_179,
    recursive_grid_value_180, recursive_grid_value_181, recursive_grid_value_182, recursive_grid_value_183, recursive_grid_value_184,
    recursive_grid_value_185, recursive_grid_value_186, recursive_grid_value_187, recursive_grid_value_188, recursive_grid_value_189,
    recursive_grid_value_190, recursive_grid_value_191, recursive_grid_value_192, recursive_grid_value_193, recursive_grid_value_194,
    recursive_grid_value_195, recursive_grid_value_196, recursive_grid_value_197, recursive_grid_value_198, recursive_grid_value_199,
    recursive_grid_value_200, recursive_grid_value_201, recursive_grid_value_202, recursive_grid_value_203, recursive_grid_value_204,
    recursive_grid_value_205, recursive_grid_value_206, recursive_grid_value_207, recursive_grid_value_208, recursive_grid_value_209,
    recursive_grid_value_210, recursive_grid_value_211, recursive_grid_value_212, recursive_grid_value_213, recursive_grid_value_214,
    recursive_grid_value_215, recursive_grid_value_216, recursive_grid_value_217, recursive_grid_value_218, recursive_grid_value_219,
    recursive_grid_value_220, recursive_grid_value_221, recursive_grid_value_222, recursive_grid_value_223, recursive_grid_value_224,
    recursive_grid_value_225, recursive_grid_value_226, recursive_grid_value_227, recursive_grid_value_228, recursive_grid_value_229,
    recursive_grid_value_230, recursive_grid_value_231, recursive_grid_value_232, recursive_grid_value_233, recursive_grid_value_234,
    recursive_grid_value_235, recursive_grid_value_236, recursive_grid_value_237, recursive_grid_value_238, recursive_grid_value_239,
    recursive_grid_value_240, recursive_grid_value_241, recursive_grid_value_242, recursive_grid_value_243, recursive_grid_value_244,
    recursive_grid_value_245, recursive_grid_value_246, recursive_grid_value_247, recursive_grid_value_248, recursive_grid_value_249,
    recursive_grid_value_250, recursive_grid_value_251, recursive_grid_value_252, recursive_grid_value_253, recursive_grid_value_254,
    recursive_grid_value_255]

theorem recursive_grid_sum_unscaled : gridListSum 256 recursiveGridCellSaving = 152523463059783 := by
  unfold gridListSum
  rw [← List.foldl_map (g := fun a b : ℕ => a + b), recursive_grid_table_verified]
  decide +kernel


end Conjectures.QuadraticPrimes.LpfBaselineDensity

open Conjectures.QuadraticPrimes.LpfBaselineDensity in
theorem Conjectures.QuadraticPrimes.LpfBaseline :
    ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000 :=
  Conjectures.QuadraticPrimes.lpfBaselineAnalyticAssembly recursive_grid_sum_unscaled
