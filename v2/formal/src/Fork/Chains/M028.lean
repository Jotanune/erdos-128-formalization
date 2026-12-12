import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM028 : List Chain := chainData% "data/fork/M028.bin"
theorem scanM028 : batch Lower.slab (dataM028.map (Chain.offer Atlas.page))
    (range lowerRows 84 96)=true := by native_decide
theorem paidM028 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 84 96 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM028
#print axioms paidM028
end L128.Bound23.Price.Fork.Chains
