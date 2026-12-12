import Projection.Deposit.Pricing
import Projection.Paid.SC_21
import Projection.Paid.SC_45
import Projection.Paid.SC_54
import Projection.Paid.SC_66
import Projection.Paid.SC_67
import Projection.Paid.SC_68
import Projection.Paid.SD_17
import Projection.Paid.SD_19
import Projection.Paid.SD_8
import Projection.Paid.SD_9
import Projection.Paid.scBlaw105
import Projection.Paid.scBlaw106
import Projection.Paid.scBlaw107
import Projection.Paid.scBlaw108
import Projection.Paid.scBlaw109
import Projection.Paid.scBlaw110
import Projection.Paid.scBlaw40
import Projection.Paid.scBlaw42
import Projection.Paid.scBlaw44
import Projection.Paid.scBlaw45
import Projection.Paid.scBlaw53
import Projection.Paid.scBlaw56
import Projection.Paid.scBlaw57
import Projection.Paid.scBlaw59
import Projection.Paid.scBlaw65
import Projection.Paid.scBlaw77
import Projection.Paid.scBlaw79
import Projection.Paid.scBlaw80
import Projection.Paid.scBlaw81
import Projection.Paid.scBlaw86
import Projection.Paid.scBlaw88
import Projection.Paid.scBlaw89
import Projection.Paid.scBlaw90
import Projection.Paid.sdAlaw10
import Projection.Paid.sdAlaw11
import Projection.Paid.sdAlaw12
import Projection.Paid.sdAlaw17
import Projection.Paid.sdAlaw18
import Projection.Paid.sdAlaw5
import Projection.Paid.sdAlaw55
import Projection.Paid.sdAlaw56
import Projection.Paid.sdAlaw6
import Projection.Paid.sdAlaw7
import Projection.Paid.sdAlaw8

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false
open Lanes
namespace Deposit
def register : List Offer := [outSC_21,outSC_45,outSC_54,outSC_66,outSC_67,outSC_68,outSD_17,outSD_19,outSD_8,outSD_9,outscBlaw105,outscBlaw106,outscBlaw107,outscBlaw108,outscBlaw109,outscBlaw110,outscBlaw40,outscBlaw42,outscBlaw44,outscBlaw45,outscBlaw53,outscBlaw56,outscBlaw57,outscBlaw59,outscBlaw65,outscBlaw77,outscBlaw79,outscBlaw80,outscBlaw81,outscBlaw86,outscBlaw88,outscBlaw89,outscBlaw90,outsdAlaw10,outsdAlaw11,outsdAlaw12,outsdAlaw17,outsdAlaw18,outsdAlaw5,outsdAlaw55,outsdAlaw56,outsdAlaw6,outsdAlaw7,outsdAlaw8]
def refer : ℕ→Tag
  | 35 => ⟨0,⟨⟨295000,314214⟩,1,41600000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 36 => ⟨1,⟨⟨295000,314214⟩,1,8320000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 37 => ⟨2,⟨⟨295000,314214⟩,1,16640000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 38 => ⟨3,⟨⟨295000,314214⟩,1,16640000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 39 => ⟨4,⟨⟨295000,314214⟩,1,166400000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 40 => ⟨5,⟨⟨295000,314214⟩,1,166400000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 41 => ⟨6,⟨⟨295000,314214⟩,1,16640000000000000000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 42 => ⟨7,⟨⟨295000,314214⟩,1,8320000000000000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 43 => ⟨8,⟨⟨295000,314214⟩,1,16640000000000000000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 44 => ⟨9,⟨⟨295000,314214⟩,1,16640000000000000000000000,[(0,⟨1,1,1⟩)]⟩⟩
  | 3029 => ⟨10,⟨⟨261700,295000⟩,1,1065600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3030 => ⟨10,⟨⟨261700,295000⟩,1,355200000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3031 => ⟨11,⟨⟨261700,295000⟩,1,10656000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3032 => ⟨11,⟨⟨261700,295000⟩,1,3552000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3033 => ⟨12,⟨⟨261700,295000⟩,1,10656000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3034 => ⟨12,⟨⟨261700,295000⟩,1,3552000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3035 => ⟨13,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3036 => ⟨13,⟨⟨261700,295000⟩,1,710400000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3037 => ⟨14,⟨⟨261700,295000⟩,1,1065600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3038 => ⟨14,⟨⟨261700,295000⟩,1,355200000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3039 => ⟨15,⟨⟨261700,295000⟩,1,1065600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3040 => ⟨15,⟨⟨261700,295000⟩,1,355200000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3041 => ⟨16,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3042 => ⟨17,⟨⟨261700,295000⟩,1,42624000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3043 => ⟨18,⟨⟨261700,295000⟩,1,340992000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3044 => ⟨19,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3045 => ⟨20,⟨⟨261700,295000⟩,1,1065600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3046 => ⟨21,⟨⟨261700,295000⟩,1,1065600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3047 => ⟨22,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3048 => ⟨23,⟨⟨261700,295000⟩,1,42624000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3049 => ⟨24,⟨⟨261700,295000⟩,1,106560000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3050 => ⟨25,⟨⟨261700,295000⟩,1,8524800000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3051 => ⟨26,⟨⟨261700,295000⟩,1,272793600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3052 => ⟨27,⟨⟨261700,295000⟩,1,1065600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3053 => ⟨28,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3054 => ⟨29,⟨⟨261700,295000⟩,1,8524800000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3055 => ⟨29,⟨⟨261700,295000⟩,1,2841600000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3056 => ⟨30,⟨⟨261700,295000⟩,1,17049600000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3057 => ⟨31,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3058 => ⟨32,⟨⟨261700,295000⟩,1,2131200000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3059 => ⟨33,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3060 => ⟨33,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3061 => ⟨34,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3062 => ⟨34,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3063 => ⟨35,⟨⟨261700,295000⟩,1,8524800000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3064 => ⟨35,⟨⟨261700,295000⟩,1,2841600000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3065 => ⟨36,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3066 => ⟨36,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3067 => ⟨37,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3068 => ⟨37,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3069 => ⟨39,⟨⟨261700,295000⟩,1,4262400000000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3070 => ⟨40,⟨⟨261700,295000⟩,1,4262400000000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3071 => ⟨38,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3072 => ⟨38,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3073 => ⟨41,⟨⟨261700,295000⟩,1,4262400000000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3074 => ⟨41,⟨⟨261700,295000⟩,1,1420800000000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3075 => ⟨42,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3076 => ⟨42,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | 3077 => ⟨43,⟨⟨261700,295000⟩,1,34099200000000000000000000,[(0,⟨6,3,0⟩)]⟩⟩
  | 3078 => ⟨43,⟨⟨261700,295000⟩,1,11366400000000000000000000,[(0,⟨14,17,20⟩)]⟩⟩
  | _ => ⟨0,⟨⟨0,0⟩,0,1,[]⟩⟩

theorem ready (bcl : Selection.Partitions.{u}) : Certified.{u} register :=
  (Certified.next (goodSC_21 bcl)
    (Certified.next (goodSC_45 bcl)
    (Certified.next (goodSC_54 bcl)
    (Certified.next (goodSC_66 bcl)
    (Certified.next (goodSC_67 bcl)
    (Certified.next (goodSC_68 bcl)
    (Certified.next (goodSD_17 bcl)
    (Certified.next (goodSD_19 bcl)
    (Certified.next (goodSD_8 bcl)
    (Certified.next (goodSD_9 bcl)
    (Certified.next (goodscBlaw105 bcl)
    (Certified.next (goodscBlaw106 bcl)
    (Certified.next (goodscBlaw107 bcl)
    (Certified.next (goodscBlaw108 bcl)
    (Certified.next (goodscBlaw109 bcl)
    (Certified.next (goodscBlaw110 bcl)
    (Certified.next (goodscBlaw40 bcl)
    (Certified.next (goodscBlaw42 bcl)
    (Certified.next (goodscBlaw44 bcl)
    (Certified.next (goodscBlaw45 bcl)
    (Certified.next (goodscBlaw53 bcl)
    (Certified.next (goodscBlaw56 bcl)
    (Certified.next (goodscBlaw57 bcl)
    (Certified.next (goodscBlaw59 bcl)
    (Certified.next (goodscBlaw65 bcl)
    (Certified.next (goodscBlaw77 bcl)
    (Certified.next (goodscBlaw79 bcl)
    (Certified.next (goodscBlaw80 bcl)
    (Certified.next (goodscBlaw81 bcl)
    (Certified.next (goodscBlaw86 bcl)
    (Certified.next (goodscBlaw88 bcl)
    (Certified.next (goodscBlaw89 bcl)
    (Certified.next (goodscBlaw90 bcl)
    (Certified.next (goodsdAlaw10 bcl)
    (Certified.next (goodsdAlaw11 bcl)
    (Certified.next (goodsdAlaw12 bcl)
    (Certified.next (goodsdAlaw17 bcl)
    (Certified.next (goodsdAlaw18 bcl)
    (Certified.next (goodsdAlaw5 bcl)
    (Certified.next (goodsdAlaw55 bcl)
    (Certified.next (goodsdAlaw56 bcl)
    (Certified.next (goodsdAlaw6 bcl)
    (Certified.next (goodsdAlaw7 bcl)
    (Certified.next (goodsdAlaw8 bcl)
    Certified.empty))))))))))))))))))))))))))))))))))))))))))))

theorem receipt : checks .reserve (priceTest register refer)=true := by native_decide
end Deposit

theorem reserve (bcl : Selection.Partitions.{u}) {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .reserve p.slab)) :=
  Deposit.paid Deposit.receipt (Deposit.ready bcl) hp
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.ready
#print axioms L128.Bound23.Price.Projection.Deposit.receipt
#print axioms L128.Bound23.Price.Projection.reserve
