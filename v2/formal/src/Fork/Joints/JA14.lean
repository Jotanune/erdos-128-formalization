import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA14 : List Joint := packedData% "data/fork/JA14.bin"
theorem scanJA14 : batch Lower.slab (dataJA14.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 384 387)=true := by native_decide
theorem paidJA14 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 384 387 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA14
#print axioms paidJA14
end L128.Bound23.Price.Fork.Joints
