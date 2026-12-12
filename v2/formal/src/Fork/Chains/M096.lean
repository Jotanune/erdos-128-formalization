import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM096 : List Chain := chainData% "data/fork/M096.bin"
theorem scanM096 : batch Lower.slab (dataM096.map (Chain.offer Atlas.page))
    (range lowerRows 288 300)=true := by native_decide
theorem paidM096 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 288 300 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM096
#print axioms paidM096
end L128.Bound23.Price.Fork.Chains
