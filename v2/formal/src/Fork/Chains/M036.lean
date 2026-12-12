import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM036 : List Chain := chainData% "data/fork/M036.bin"
theorem scanM036 : batch Lower.slab (dataM036.map (Chain.offer Atlas.page))
    (range lowerRows 108 120)=true := by native_decide
theorem paidM036 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 108 120 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM036
#print axioms paidM036
end L128.Bound23.Price.Fork.Chains
