import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA01 : List Joint := jointData% "data/fork/JA01.bin"
theorem scanJA01 : batch Lower.slab (dataJA01.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 345 348)=true := by native_decide
theorem paidJA01 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 345 348 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA01
#print axioms paidJA01
end L128.Bound23.Price.Fork.Joints
