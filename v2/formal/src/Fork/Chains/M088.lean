import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM088 : List Chain := chainData% "data/fork/M088.bin"
theorem scanM088 : batch Lower.slab (dataM088.map (Chain.offer Atlas.page))
    (range lowerRows 264 276)=true := by native_decide
theorem paidM088 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 264 276 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM088
#print axioms paidM088
end L128.Bound23.Price.Fork.Chains
