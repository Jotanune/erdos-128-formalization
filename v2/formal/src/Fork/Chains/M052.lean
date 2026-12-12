import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM052 : List Chain := chainData% "data/fork/M052.bin"
theorem scanM052 : batch Lower.slab (dataM052.map (Chain.offer Atlas.page))
    (range lowerRows 156 168)=true := by native_decide
theorem paidM052 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 156 168 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM052
#print axioms paidM052
end L128.Bound23.Price.Fork.Chains
