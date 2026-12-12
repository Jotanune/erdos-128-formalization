import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA06 : List Joint := jointData% "data/fork/JA06.bin"
theorem scanJA06 : batch Lower.slab (dataJA06.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 360 363)=true := by native_decide
theorem paidJA06 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 360 363 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA06
#print axioms paidJA06
end L128.Bound23.Price.Fork.Joints
