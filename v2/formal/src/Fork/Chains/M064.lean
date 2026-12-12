import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM064 : List Chain := chainData% "data/fork/M064.bin"
theorem scanM064 : batch Lower.slab (dataM064.map (Chain.offer Atlas.page))
    (range lowerRows 192 204)=true := by native_decide
theorem paidM064 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 192 204 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM064
#print axioms paidM064
end L128.Bound23.Price.Fork.Chains
