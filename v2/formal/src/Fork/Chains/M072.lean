import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM072 : List Chain := chainData% "data/fork/M072.bin"
theorem scanM072 : batch Lower.slab (dataM072.map (Chain.offer Atlas.page))
    (range lowerRows 216 228)=true := by native_decide
theorem paidM072 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 216 228 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM072
#print axioms paidM072
end L128.Bound23.Price.Fork.Chains
