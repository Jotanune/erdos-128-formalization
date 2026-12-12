import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJE03 : List Joint := packedData% "data/fork/JE03.bin"
theorem scanJE03 : batch UpperB.slab (dataJE03.map (Joint.offer Atlas.page UpperB.slab))
    (range highRows 6 8)=true := by native_decide
theorem paidJE03 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperB.slab highRows 6 8 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperB.slab) scanJE03
#print axioms paidJE03
end L128.Bound23.Price.Fork.Joints
