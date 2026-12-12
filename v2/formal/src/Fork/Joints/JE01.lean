import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJE01 : List Joint := packedData% "data/fork/JE01.bin"
theorem scanJE01 : batch UpperB.slab (dataJE01.map (Joint.offer Atlas.page UpperB.slab))
    (range highRows 2 4)=true := by native_decide
theorem paidJE01 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperB.slab highRows 2 4 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperB.slab) scanJE01
#print axioms paidJE01
end L128.Bound23.Price.Fork.Joints
