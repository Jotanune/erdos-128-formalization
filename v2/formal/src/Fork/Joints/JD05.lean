import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJD05 : List Joint := packedData% "data/fork/JD05.bin"
theorem scanJD05 : batch UpperA.slab (dataJD05.map (Joint.offer Atlas.page UpperA.slab))
    (range upRows 10 12)=true := by native_decide
theorem paidJD05 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperA.slab upRows 10 12 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperA.slab) scanJD05
#print axioms paidJD05
end L128.Bound23.Price.Fork.Joints
