import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJE05 : List Joint := packedData% "data/fork/JE05.bin"
theorem scanJE05 : batch UpperB.slab (dataJE05.map (Joint.offer Atlas.page UpperB.slab))
    (range highRows 10 12)=true := by native_decide
theorem paidJE05 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperB.slab highRows 10 12 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperB.slab) scanJE05
#print axioms paidJE05
end L128.Bound23.Price.Fork.Joints
