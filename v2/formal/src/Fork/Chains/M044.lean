import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM044 : List Chain := chainData% "data/fork/M044.bin"
theorem scanM044 : batch Lower.slab (dataM044.map (Chain.offer Atlas.page))
    (range lowerRows 132 144)=true := by native_decide
theorem paidM044 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 132 144 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM044
#print axioms paidM044
end L128.Bound23.Price.Fork.Chains
