import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM040 : List Chain := chainData% "data/fork/M040.bin"
theorem scanM040 : batch Lower.slab (dataM040.map (Chain.offer Atlas.page))
    (range lowerRows 120 132)=true := by native_decide
theorem paidM040 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 120 132 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM040
#print axioms paidM040
end L128.Bound23.Price.Fork.Chains
