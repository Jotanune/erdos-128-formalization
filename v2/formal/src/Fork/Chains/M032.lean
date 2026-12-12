import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM032 : List Chain := chainData% "data/fork/M032.bin"
theorem scanM032 : batch Lower.slab (dataM032.map (Chain.offer Atlas.page))
    (range lowerRows 96 108)=true := by native_decide
theorem paidM032 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 96 108 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM032
#print axioms paidM032
end L128.Bound23.Price.Fork.Chains
