import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJD04 : List Joint := packedData% "data/fork/JD04.bin"
theorem scanJD04 : batch UpperA.slab (dataJD04.map (Joint.offer Atlas.page UpperA.slab))
    (range upRows 8 10)=true := by native_decide
theorem paidJD04 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperA.slab upRows 8 10 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperA.slab) scanJD04
#print axioms paidJD04
end L128.Bound23.Price.Fork.Joints
