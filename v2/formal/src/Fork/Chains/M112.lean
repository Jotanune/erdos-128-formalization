import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM112 : List Chain := chainData% "data/fork/M112.bin"
theorem scanM112 : batch Lower.slab (dataM112.map (Chain.offer Atlas.page))
    (range lowerRows 336 342)=true := by native_decide
theorem paidM112 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 336 342 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM112
#print axioms paidM112
end L128.Bound23.Price.Fork.Chains
