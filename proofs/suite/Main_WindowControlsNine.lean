import Main_WindowControlsSubsets
import Main_WindowControlsPaired

namespace SparseHalfSuite.CriticalControls
def fixedEdge (i j : Fin 18) : Nat := if fixedGraph.adj i.val j.val then 1 else 0

def choices : List (Fin 18) := List.finRange 18

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nine_pass : Subsets.test fixedEdge 9 10 ∅ 0 choices=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.nine_pass
end SparseHalfSuite.CriticalControls
