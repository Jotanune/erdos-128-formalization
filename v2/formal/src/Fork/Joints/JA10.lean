import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA10 : List Joint := jointData% "data/fork/JA10.bin"
theorem scanJA10 : batch Lower.slab (dataJA10.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 372 375)=true := by native_decide
theorem paidJA10 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 372 375 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA10
#print axioms paidJA10
end L128.Bound23.Price.Fork.Joints
