import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM000 : List Chain := chainData% "data/fork/M000.bin"
theorem scanM000 : batch Lower.slab (dataM000.map (Chain.offer Atlas.page))
    (range lowerRows 0 12)=true := by native_decide
theorem paidM000 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 0 12 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM000
#print axioms paidM000
end L128.Bound23.Price.Fork.Chains
