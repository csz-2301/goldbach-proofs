import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1A0
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1A1
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1A2
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1A3
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1A4
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1B
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec1C

noncomputable section
namespace M847f.Exec1
open M847f.Const M847f.Pipeline

noncomputable def baseData : BaseData :=
  ⟨h1_0.val, h1_1.val, h1_2.val, h1_3.val, h1_4.val, h1_5.val, h1_6.val, h1_7.val, h1_8.val, h1_9.val, h1_10.val,
   g1_0.val, g1_1.val, g1_2.val,
   50, 636036141, 224, 2906875721, 1248, 16750856612, 7746, 103091627338, 46084, 611716229326, 274116, 3641229453971, 1634823, 21717022743017, 9746350, 129465888240376, 58101022, 771788752845583, 346365299, 4600970572236179, 1966741195, 25419730553470218,
   2382918157, 514079610004527186, 2382918158⟩

theorem baseData_valid : baseData.Valid :=
  baseData_valid_of_chunks baseData
    h1_0_v h1_1_v h1_2_v h1_3_v h1_4_v h1_5_v h1_6_v h1_7_v h1_8_v h1_9_v h1_10_v
    g1_0_v g1_1_v g1_2_v
    (by decide) (by decide) (by decide)

end M847f.Exec1
end
