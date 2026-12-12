import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA03 : List Joint := jointData% "data/fork/JA03.bin"
theorem scanJA03 : batch Lower.slab (dataJA03.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 351 354)=true := by native_decide
theorem paidJA03 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 351 354 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA03
#print axioms paidJA03
end L128.Bound23.Price.Fork.Joints
