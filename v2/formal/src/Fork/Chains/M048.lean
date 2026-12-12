import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM048 : List Chain := chainData% "data/fork/M048.bin"
theorem scanM048 : batch Lower.slab (dataM048.map (Chain.offer Atlas.page))
    (range lowerRows 144 156)=true := by native_decide
theorem paidM048 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 144 156 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM048
#print axioms paidM048
end L128.Bound23.Price.Fork.Chains
