import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA08 : List Joint := jointData% "data/fork/JA08.bin"
theorem scanJA08 : batch Lower.slab (dataJA08.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 366 369)=true := by native_decide
theorem paidJA08 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 366 369 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA08
#print axioms paidJA08
end L128.Bound23.Price.Fork.Joints
