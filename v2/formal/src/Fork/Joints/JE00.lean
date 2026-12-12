import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJE00 : List Joint := packedData% "data/fork/JE00.bin"
theorem scanJE00 : batch UpperB.slab (dataJE00.map (Joint.offer Atlas.page UpperB.slab))
    (range highRows 0 2)=true := by native_decide
theorem paidJE00 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperB.slab highRows 0 2 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperB.slab) scanJE00
#print axioms paidJE00
end L128.Bound23.Price.Fork.Joints
