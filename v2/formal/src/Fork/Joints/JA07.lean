import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA07 : List Joint := jointData% "data/fork/JA07.bin"
theorem scanJA07 : batch Lower.slab (dataJA07.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 363 366)=true := by native_decide
theorem paidJA07 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 363 366 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA07
#print axioms paidJA07
end L128.Bound23.Price.Fork.Joints
