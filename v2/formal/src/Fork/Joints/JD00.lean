import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJD00 : List Joint := packedData% "data/fork/JD00.bin"
theorem scanJD00 : batch UpperA.slab (dataJD00.map (Joint.offer Atlas.page UpperA.slab))
    (range upRows 0 2)=true := by native_decide
theorem paidJD00 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperA.slab upRows 0 2 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperA.slab) scanJD00
#print axioms paidJD00
end L128.Bound23.Price.Fork.Joints
