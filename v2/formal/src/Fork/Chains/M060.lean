import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM060 : List Chain := chainData% "data/fork/M060.bin"
theorem scanM060 : batch Lower.slab (dataM060.map (Chain.offer Atlas.page))
    (range lowerRows 180 192)=true := by native_decide
theorem paidM060 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 180 192 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM060
#print axioms paidM060
end L128.Bound23.Price.Fork.Chains
