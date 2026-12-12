import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA13 : List Joint := packedData% "data/fork/JA13.bin"
theorem scanJA13 : batch Lower.slab (dataJA13.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 381 384)=true := by native_decide
theorem paidJA13 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 381 384 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA13
#print axioms paidJA13
end L128.Bound23.Price.Fork.Joints
