import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA05 : List Joint := jointData% "data/fork/JA05.bin"
theorem scanJA05 : batch Lower.slab (dataJA05.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 357 360)=true := by native_decide
theorem paidJA05 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 357 360 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA05
#print axioms paidJA05
end L128.Bound23.Price.Fork.Joints
