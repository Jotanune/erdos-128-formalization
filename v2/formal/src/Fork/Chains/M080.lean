import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM080 : List Chain := chainData% "data/fork/M080.bin"
theorem scanM080 : batch Lower.slab (dataM080.map (Chain.offer Atlas.page))
    (range lowerRows 240 252)=true := by native_decide
theorem paidM080 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 240 252 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM080
#print axioms paidM080
end L128.Bound23.Price.Fork.Chains
