import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM100 : List Chain := chainData% "data/fork/M100.bin"
theorem scanM100 : batch Lower.slab (dataM100.map (Chain.offer Atlas.page))
    (range lowerRows 300 312)=true := by native_decide
theorem paidM100 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 300 312 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM100
#print axioms paidM100
end L128.Bound23.Price.Fork.Chains
