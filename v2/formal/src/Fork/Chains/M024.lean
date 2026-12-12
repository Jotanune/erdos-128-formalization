import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM024 : List Chain := chainData% "data/fork/M024.bin"
theorem scanM024 : batch Lower.slab (dataM024.map (Chain.offer Atlas.page))
    (range lowerRows 72 84)=true := by native_decide
theorem paidM024 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 72 84 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM024
#print axioms paidM024
end L128.Bound23.Price.Fork.Chains
