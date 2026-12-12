import Ramp.Location
import Bound23.Terms.D1600
import Bound23.UpperA
import Ramp.Data.C018
import Ramp.Data.C019
import Ramp.Data.C020
import Ramp.Data.C021
import Ramp.Data.C022
import Ramp.Data.C023
import Ramp.Data.C024
import Ramp.Data.C025
import Ramp.Data.C026
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookD1600 : List Quote := (((values018 ++ values019) ++ (values020 ++ values021)) ++ ((values022 ++ values023) ++ (values024 ++ (values025 ++ values026))))
def linksD1600 : List Use := [⟨2,4,false⟩,⟨3,4,false⟩,⟨4,4,false⟩,⟨5,4,false⟩,⟨6,4,false⟩,⟨7,4,false⟩,⟨8,4,false⟩,⟨9,4,false⟩,⟨10,4,false⟩,⟨11,4,false⟩,⟨12,4,false⟩,⟨13,4,false⟩,⟨14,4,false⟩,⟨15,4,false⟩,⟨16,4,false⟩,⟨17,4,false⟩,⟨18,4,false⟩,⟨19,4,false⟩,⟨20,8,false⟩,⟨21,4,false⟩,⟨22,4,false⟩,⟨23,4,false⟩,⟨24,4,false⟩,⟨25,8,false⟩,⟨26,4,false⟩,⟨27,4,false⟩,⟨28,4,false⟩,⟨29,4,false⟩,⟨30,4,false⟩,⟨31,4,false⟩,⟨32,4,false⟩,⟨33,8,false⟩,⟨34,4,false⟩,⟨35,8,false⟩,⟨36,4,false⟩,⟨37,4,false⟩,⟨38,4,false⟩,⟨39,4,false⟩,⟨40,4,false⟩,⟨41,8,false⟩,⟨42,8,false⟩,⟨43,4,false⟩,⟨44,4,false⟩,⟨45,4,false⟩,⟨46,4,false⟩,⟨47,4,false⟩,⟨48,4,false⟩,⟨49,4,false⟩,⟨50,4,false⟩,⟨51,4,false⟩,⟨52,4,false⟩,⟨53,4,false⟩,⟨54,4,false⟩,⟨55,4,false⟩,⟨56,4,false⟩,⟨57,1976000000000,false⟩,⟨58,1976000000000,false⟩,⟨59,7904000,false⟩,⟨60,31616000,false⟩,⟨61,1976000,false⟩,⟨62,1976000,false⟩,⟨63,197600000,false⟩,⟨64,63232000,false⟩,⟨65,1976000,false⟩,⟨66,7904000,false⟩,⟨67,7904000,false⟩,⟨68,30875000000,false⟩,⟨69,1976000,false⟩,⟨70,1976000,false⟩,⟨71,63232000,false⟩,⟨72,63232000,false⟩,⟨73,3952000,false⟩,⟨74,63232000,false⟩,⟨75,63232000,false⟩,⟨76,126464000,false⟩,⟨77,1976000,false⟩,⟨78,988000000000,false⟩,⟨79,988000000000,false⟩,⟨80,1976000000000,false⟩,⟨81,1976000000000,false⟩,⟨82,1976000,false⟩,⟨83,7904000,false⟩,⟨84,7904000,false⟩,⟨85,1929687500,false⟩,⟨86,7904000,false⟩,⟨87,63232000,false⟩,⟨88,7904000,false⟩,⟨89,1976000,false⟩,⟨90,7904000,false⟩,⟨91,1976000,false⟩,⟨92,1976000,false⟩,⟨93,1976000,false⟩,⟨94,4,false⟩,⟨95,4,false⟩,⟨96,4,false⟩,⟨97,8,false⟩,⟨98,4,false⟩,⟨99,4,false⟩,⟨100,4,false⟩,⟨101,4,false⟩]
theorem ownedD1600 (bcl : Selection.Partitions.{u}) : Approved.{u} bookD1600 := (and_merge (and_merge (and_merge (paid018 bcl) (paid019 bcl)) (and_merge (paid020 bcl) (paid021 bcl))) (and_merge (and_merge (paid022 bcl) (paid023 bcl)) (and_merge (paid024 bcl) (and_merge (paid025 bcl) (paid026 bcl)))))
theorem auditD1600 : Operator.test bookD1600.toArray .east UpperA.slab
    (D1600.entries.filter (Ramp.belongs UpperA.slab)) linksD1600 = true := by native_decide
theorem paidD1600 (bcl : Selection.Partitions.{u}) : Ramp.Covers.{u} UpperA.slab D1600.entries :=
  use_all (ownedD1600 bcl) auditD1600
#print axioms paidD1600
end L128.Bound23.Ramp.Data
