import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM084 : List Chain := chainData% "data/fork/M084.bin"
theorem scanM084 : batch Lower.slab (dataM084.map (Chain.offer Atlas.page))
    (range lowerRows 252 264)=true := by native_decide
theorem paidM084 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 252 264 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM084
#print axioms paidM084
end L128.Bound23.Price.Fork.Chains
