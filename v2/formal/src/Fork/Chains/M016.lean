import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM016 : List Chain := chainData% "data/fork/M016.bin"
theorem scanM016 : batch Lower.slab (dataM016.map (Chain.offer Atlas.page))
    (range lowerRows 48 60)=true := by native_decide
theorem paidM016 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 48 60 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM016
#print axioms paidM016
end L128.Bound23.Price.Fork.Chains
