import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA12 : List Joint := packedData% "data/fork/JA12.bin"
theorem scanJA12 : batch Lower.slab (dataJA12.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 378 381)=true := by native_decide
theorem paidJA12 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 378 381 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA12
#print axioms paidJA12
end L128.Bound23.Price.Fork.Joints
