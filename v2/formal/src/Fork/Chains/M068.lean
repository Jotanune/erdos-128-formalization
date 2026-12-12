import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM068 : List Chain := chainData% "data/fork/M068.bin"
theorem scanM068 : batch Lower.slab (dataM068.map (Chain.offer Atlas.page))
    (range lowerRows 204 216)=true := by native_decide
theorem paidM068 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 204 216 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM068
#print axioms paidM068
end L128.Bound23.Price.Fork.Chains
