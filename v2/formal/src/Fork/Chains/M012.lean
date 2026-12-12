import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM012 : List Chain := chainData% "data/fork/M012.bin"
theorem scanM012 : batch Lower.slab (dataM012.map (Chain.offer Atlas.page))
    (range lowerRows 36 48)=true := by native_decide
theorem paidM012 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 36 48 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM012
#print axioms paidM012
end L128.Bound23.Price.Fork.Chains
