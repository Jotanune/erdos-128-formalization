import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJD03 : List Joint := packedData% "data/fork/JD03.bin"
theorem scanJD03 : batch UpperA.slab (dataJD03.map (Joint.offer Atlas.page UpperA.slab))
    (range upRows 6 8)=true := by native_decide
theorem paidJD03 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperA.slab upRows 6 8 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperA.slab) scanJD03
#print axioms paidJD03
end L128.Bound23.Price.Fork.Joints
