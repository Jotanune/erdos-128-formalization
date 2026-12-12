import Operator.Uses
import Bound23.Terms.B2800
import Bound23.West
import Operator.Data.C030
import Operator.Data.C031
import Operator.Data.C032
import Operator.Data.C033
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def bookB2800 : List Quote := ((values030 ++ values031) ++ (values032 ++ values033))
def linksB2800 : List Use := [⟨3,40,true⟩,⟨4,480000,false⟩,⟨4,160000,true⟩,⟨5,120,false⟩,⟨5,40,true⟩,⟨6,120,false⟩,⟨6,40,true⟩,⟨7,120,false⟩,⟨7,40,true⟩,⟨8,120,false⟩,⟨8,40,true⟩,⟨9,240,false⟩,⟨9,80,true⟩,⟨10,120,false⟩,⟨10,40,true⟩,⟨11,120,false⟩,⟨11,40,true⟩,⟨12,120,false⟩,⟨12,40,true⟩,⟨13,1920,false⟩,⟨13,640,true⟩,⟨14,480,false⟩,⟨14,160,true⟩,⟨15,120,false⟩,⟨15,40,true⟩,⟨16,120,false⟩,⟨16,40,true⟩,⟨17,480,false⟩,⟨17,160,true⟩,⟨18,48,false⟩,⟨18,16,true⟩,⟨19,24,false⟩,⟨19,8,true⟩,⟨20,24,false⟩,⟨20,8,true⟩,⟨21,24,false⟩,⟨21,8,true⟩,⟨22,24,false⟩,⟨22,8,true⟩,⟨23,24,false⟩,⟨23,8,true⟩,⟨24,24,false⟩,⟨24,8,true⟩,⟨25,24,false⟩,⟨25,8,true⟩,⟨26,24,false⟩,⟨26,8,true⟩,⟨27,24,false⟩,⟨27,8,true⟩,⟨28,24,false⟩,⟨28,8,true⟩,⟨29,24,false⟩,⟨29,8,true⟩,⟨30,24,false⟩,⟨30,8,true⟩,⟨31,24,false⟩,⟨31,8,true⟩,⟨32,48,false⟩,⟨32,16,true⟩,⟨33,48,false⟩,⟨33,16,true⟩,⟨34,24,false⟩,⟨34,8,true⟩,⟨35,24,false⟩,⟨35,8,true⟩,⟨36,668350476562500000000000000,false⟩,⟨36,222783492187500000000000000,true⟩,⟨37,6935541210937500000000000,false⟩,⟨37,2311847070312500000000000,true⟩,⟨38,396051651562500000000000000,false⟩,⟨38,132017217187500000000000000,true⟩,⟨39,1983896894531250000000000000,false⟩,⟨39,661298964843750000000000000,true⟩,⟨40,250009478400000000000000000000,false⟩,⟨40,83336492800000000000000000000,true⟩,⟨41,5821041120000000000000000000000,false⟩,⟨41,1940347040000000000000000000000,true⟩,⟨42,25427888085937500000000000,false⟩,⟨42,8475962695312500000000000,true⟩,⟨43,6124599375000000000000000,false⟩,⟨43,2041533125000000000000000,true⟩,⟨44,3323296582031250000000000,false⟩,⟨44,1107765527343750000000000,true⟩,⟨45,203049550781250000000000000,false⟩,⟨45,67683183593750000000000000,true⟩,⟨46,614739289453125000000000000,false⟩,⟨46,204913096484375000000000000,true⟩,⟨47,7338049200000000000000000000,false⟩,⟨47,2446016400000000000000000000,true⟩,⟨48,1031702578125000000000000000,false⟩,⟨48,343900859375000000000000000,true⟩,⟨49,13965175781250000000000,false⟩,⟨49,4655058593750000000000,true⟩,⟨50,1237849687500000000000000,false⟩,⟨50,412616562500000000000000,true⟩,⟨51,49146001171875000000000000,false⟩,⟨51,16382000390625000000000000,true⟩,⟨52,7606010742187500000000,false⟩,⟨52,2535336914062500000000,true⟩,⟨53,37984395000000000000000000,false⟩]
theorem ownedB2800 : Approved.{u} bookB2800 := (and_merge (and_merge paid030 paid031) (and_merge paid032 paid033))
theorem auditB2800 : Operator.test bookB2800.toArray .west West.slab
    (B2800.entries.filter (belongs West.slab)) linksB2800 = true := by native_decide
theorem paidB2800 : Covers.{u} West.slab B2800.entries :=
  use_all ownedB2800 auditB2800
#print axioms paidB2800
end L128.Bound23.Operator.Data
