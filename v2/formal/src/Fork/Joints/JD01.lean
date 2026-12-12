import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJD01 : List Joint := packedData% "data/fork/JD01.bin"
theorem scanJD01 : batch UpperA.slab (dataJD01.map (Joint.offer Atlas.page UpperA.slab))
    (range upRows 2 4)=true := by native_decide
theorem paidJD01 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperA.slab upRows 2 4 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperA.slab) scanJD01
#print axioms paidJD01
end L128.Bound23.Price.Fork.Joints
