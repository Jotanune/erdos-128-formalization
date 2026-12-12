import Fork.Frames
import Fork.JReader
namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataJA09 : List Joint := jointData% "data/fork/JA09.bin"
theorem scanJA09 : batch Lower.slab (dataJA09.map (Joint.offer Atlas.page Lower.slab))
    (range lowerRows 369 372)=true := by native_decide
theorem paidJA09 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 369 372 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Joint.promise bcl Atlas.complete Lower.slab) scanJA09
#print axioms paidJA09
end L128.Bound23.Price.Fork.Joints
