import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA11 : List Joint := jointData% "data/fork/JA11.bin"
theorem scanJA11 : batch Lower.slab (dataJA11.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 375 378)=true := by native_decide
theorem paidJA11 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 375 378 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA11
#print axioms paidJA11
end L128.Bound23.Price.Fork.Joints
