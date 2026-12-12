import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJE04 : List Joint := packedData% "data/fork/JE04.bin"
theorem scanJE04 : batch UpperB.slab (dataJE04.map (Joint.offer Atlas.page UpperB.slab))
    (range highRows 8 10)=true := by native_decide
theorem paidJE04 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperB.slab highRows 8 10 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperB.slab) scanJE04
#print axioms paidJE04
end L128.Bound23.Price.Fork.Joints
