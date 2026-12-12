import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA04 : List Joint := jointData% "data/fork/JA04.bin"
theorem scanJA04 : batch Lower.slab (dataJA04.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 354 357)=true := by native_decide
theorem paidJA04 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 354 357 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA04
#print axioms paidJA04
end L128.Bound23.Price.Fork.Joints
