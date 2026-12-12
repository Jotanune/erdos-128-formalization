import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM092 : List Chain := chainData% "data/fork/M092.bin"
theorem scanM092 : batch Lower.slab (dataM092.map (Chain.offer Atlas.page))
    (range lowerRows 276 288)=true := by native_decide
theorem paidM092 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 276 288 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM092
#print axioms paidM092
end L128.Bound23.Price.Fork.Chains
