import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJC02 : List Joint := packedData% "data/fork/JC02.bin"
theorem scanJC02 : batch Central.slab (dataJC02.map (Joint.offer Atlas.page Central.slab))
    (range midRows 0 1)=true := by native_decide
theorem paidJC02 (bcl : Selection.Partitions.{u}) :
    Span.{u} Central.slab midRows 0 1 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Central.slab) scanJC02
#print axioms paidJC02
end L128.Bound23.Price.Fork.Joints
