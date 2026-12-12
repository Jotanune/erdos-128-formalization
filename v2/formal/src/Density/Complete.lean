import Density.Ready
import Density.Hosts0
import Density.Hosts2
import Density.Hosts12
import Density.Hosts24
import Density.Hosts36
import Density.Hosts48
import Density.Hosts60
import Density.Hosts72
import Density.Hosts84
import Density.Hosts96
import Density.Hosts108
import Density.Hosts120
import Density.Hosts132
import Density.Hosts144
import Density.Hosts156
import Density.Hosts168
import Density.Hosts180
import Density.Hosts192
import Density.Hosts204
import Density.Hosts216
import Density.Hosts228
import Density.Hosts240
import Density.Hosts252
import Density.Hosts264
import Density.Hosts276
import Density.Hosts288
import Density.Hosts300
import Density.Hosts312
import Density.Hosts324
import Density.Hosts336
import Density.Hosts348
import Density.Hosts360
import Density.Hosts372
import Density.Hosts384
import Density.Hosts396
import Density.Hosts408

/-! Each host appears once in this directed-sign check. Every ordered labelling in every orbit is explicitly included. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem hosts0_12 : Signed witness 0 12 :=
  Signed.join (accept checked trial0) (accept checked trial2)

theorem hosts12_24 : Signed witness 12 24 :=
  Signed.join (accept checked trial12) (accept checked trial24)

theorem hosts36_24 : Signed witness 36 24 :=
  Signed.join (accept checked trial36) (accept checked trial48)

theorem hosts60_24 : Signed witness 60 24 :=
  Signed.join (accept checked trial60) (accept checked trial72)

theorem hosts84_24 : Signed witness 84 24 :=
  Signed.join (accept checked trial84) (accept checked trial96)

theorem hosts108_24 : Signed witness 108 24 :=
  Signed.join (accept checked trial108) (accept checked trial120)

theorem hosts132_24 : Signed witness 132 24 :=
  Signed.join (accept checked trial132) (accept checked trial144)

theorem hosts156_24 : Signed witness 156 24 :=
  Signed.join (accept checked trial156) (accept checked trial168)

theorem hosts180_24 : Signed witness 180 24 :=
  Signed.join (accept checked trial180) (accept checked trial192)

theorem hosts204_24 : Signed witness 204 24 :=
  Signed.join (accept checked trial204) (accept checked trial216)

theorem hosts228_24 : Signed witness 228 24 :=
  Signed.join (accept checked trial228) (accept checked trial240)

theorem hosts252_24 : Signed witness 252 24 :=
  Signed.join (accept checked trial252) (accept checked trial264)

theorem hosts276_24 : Signed witness 276 24 :=
  Signed.join (accept checked trial276) (accept checked trial288)

theorem hosts300_24 : Signed witness 300 24 :=
  Signed.join (accept checked trial300) (accept checked trial312)

theorem hosts324_24 : Signed witness 324 24 :=
  Signed.join (accept checked trial324) (accept checked trial336)

theorem hosts348_24 : Signed witness 348 24 :=
  Signed.join (accept checked trial348) (accept checked trial360)

theorem hosts372_24 : Signed witness 372 24 :=
  Signed.join (accept checked trial372) (accept checked trial384)

theorem hosts396_14 : Signed witness 396 14 :=
  Signed.join (accept checked trial396) (accept checked trial408)

theorem hosts0_36 : Signed witness 0 36 :=
  Signed.join hosts0_12 hosts12_24

theorem hosts36_48 : Signed witness 36 48 :=
  Signed.join hosts36_24 hosts60_24

theorem hosts84_48 : Signed witness 84 48 :=
  Signed.join hosts84_24 hosts108_24

theorem hosts132_48 : Signed witness 132 48 :=
  Signed.join hosts132_24 hosts156_24

theorem hosts180_48 : Signed witness 180 48 :=
  Signed.join hosts180_24 hosts204_24

theorem hosts228_48 : Signed witness 228 48 :=
  Signed.join hosts228_24 hosts252_24

theorem hosts276_48 : Signed witness 276 48 :=
  Signed.join hosts276_24 hosts300_24

theorem hosts324_48 : Signed witness 324 48 :=
  Signed.join hosts324_24 hosts348_24

theorem hosts372_38 : Signed witness 372 38 :=
  Signed.join hosts372_24 hosts396_14

theorem hosts0_84 : Signed witness 0 84 :=
  Signed.join hosts0_36 hosts36_48

theorem hosts84_96 : Signed witness 84 96 :=
  Signed.join hosts84_48 hosts132_48

theorem hosts180_96 : Signed witness 180 96 :=
  Signed.join hosts180_48 hosts228_48

theorem hosts276_96 : Signed witness 276 96 :=
  Signed.join hosts276_48 hosts324_48

theorem hosts0_180 : Signed witness 0 180 :=
  Signed.join hosts0_84 hosts84_96

theorem hosts180_192 : Signed witness 180 192 :=
  Signed.join hosts180_96 hosts276_96

theorem hosts0_372 : Signed witness 0 372 :=
  Signed.join hosts0_180 hosts180_192

theorem hosts0_410 : Signed witness 0 410 :=
  Signed.join hosts0_372 hosts372_38

theorem all_negative : Negative witness.score := Signed.all hosts0_410

end L128.Density.Data
#print axioms L128.Density.Data.all_negative
