import Fork.Frames
namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def dataM104 : List Chain := chainData% "data/fork/M104.bin"
theorem scanM104 : batch Lower.slab (dataM104.map (Chain.offer Atlas.page))
    (range lowerRows 312 324)=true := by native_decide
theorem paidM104 (bcl : Selection.Partitions.{u}) :
    Span.{u} Lower.slab lowerRows 312 324 :=
  certifies (by decide +kernel) (by decide +kernel)
    (Chain.promise bcl Atlas.complete (by decide +kernel)) scanM104
#print axioms paidM104
end L128.Bound23.Price.Fork.Chains
