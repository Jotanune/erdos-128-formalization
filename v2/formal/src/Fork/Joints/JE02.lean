import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJE02 : List Joint := packedData% "data/fork/JE02.bin"
theorem scanJE02 : batch UpperB.slab (dataJE02.map (Joint.offer Atlas.page UpperB.slab))
    (range highRows 4 6)=true := by native_decide
theorem paidJE02 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperB.slab highRows 4 6 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperB.slab) scanJE02
#print axioms paidJE02
end L128.Bound23.Price.Fork.Joints
