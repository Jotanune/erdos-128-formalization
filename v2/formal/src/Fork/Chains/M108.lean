import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM108 : List Chain := chainData% "data/fork/M108.bin"
theorem scanM108 : batch Lower.slab (dataM108.map (Chain.offer Atlas.page))
    (range lowerRows 324 336)=true := by native_decide
theorem paidM108 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 324 336 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM108
#print axioms paidM108
end L128.Bound23.Price.Fork.Chains
