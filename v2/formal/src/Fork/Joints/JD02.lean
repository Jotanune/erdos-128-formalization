import Fork.Frames
import Fork.Packed
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJD02 : List Joint := packedData% "data/fork/JD02.bin"
theorem scanJD02 : batch UpperA.slab (dataJD02.map (Joint.offer Atlas.page UpperA.slab))
    (range upRows 4 6)=true := by native_decide
theorem paidJD02 (bcl : Selection.Partitions.{u}) :
    Span.{u} UpperA.slab upRows 4 6 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete UpperA.slab) scanJD02
#print axioms paidJD02
end L128.Bound23.Price.Fork.Joints
