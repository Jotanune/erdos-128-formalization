import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM020 : List Chain := chainData% "data/fork/M020.bin"
theorem scanM020 : batch Lower.slab (dataM020.map (Chain.offer Atlas.page))
    (range lowerRows 60 72)=true := by native_decide
theorem paidM020 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 60 72 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM020
#print axioms paidM020
end L128.Bound23.Price.Fork.Chains
