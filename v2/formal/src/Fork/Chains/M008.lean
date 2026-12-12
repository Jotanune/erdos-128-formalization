import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM008 : List Chain := chainData% "data/fork/M008.bin"
theorem scanM008 : batch Lower.slab (dataM008.map (Chain.offer Atlas.page))
    (range lowerRows 24 36)=true := by native_decide
theorem paidM008 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 24 36 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM008
#print axioms paidM008
end L128.Bound23.Price.Fork.Chains
