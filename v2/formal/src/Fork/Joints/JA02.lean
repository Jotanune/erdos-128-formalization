import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA02 : List Joint := jointData% "data/fork/JA02.bin"
theorem scanJA02 : batch Lower.slab (dataJA02.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 348 351)=true := by native_decide
theorem paidJA02 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 348 351 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA02
#print axioms paidJA02
end L128.Bound23.Price.Fork.Joints
