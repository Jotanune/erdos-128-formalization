import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA00 : List Joint := jointData% "data/fork/JA00.bin"
theorem scanJA00 : batch Lower.slab (dataJA00.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 342 345)=true := by native_decide
theorem paidJA00 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 342 345 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA00
#print axioms paidJA00
end L128.Bound23.Price.Fork.Joints
