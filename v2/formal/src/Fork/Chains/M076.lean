import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM076 : List Chain := chainData% "data/fork/M076.bin"
theorem scanM076 : batch Lower.slab (dataM076.map (Chain.offer Atlas.page))
    (range lowerRows 228 240)=true := by native_decide
theorem paidM076 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 228 240 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM076
#print axioms paidM076
end L128.Bound23.Price.Fork.Chains
