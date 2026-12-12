import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM056 : List Chain := chainData% "data/fork/M056.bin"
theorem scanM056 : batch Lower.slab (dataM056.map (Chain.offer Atlas.page))
    (range lowerRows 168 180)=true := by native_decide
theorem paidM056 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 168 180 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM056
#print axioms paidM056
end L128.Bound23.Price.Fork.Chains
