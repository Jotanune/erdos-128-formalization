import Main_PolicyHybridWalk
import R4_Hub
import R4_IterBarrier
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

abbrev witnessEdge (g : Graph) (i j : Fin g.units.size) : Prop := g.adj i j=true

/-- Distinct nonneighbors have a common neighbor. This gives both diameter at most
two and a triangle on the addition of any missing edge. -/
abbrev MaximalWitness (g : Graph) :=
  g.units.size=16 ∧ g.valid=true ∧
  (∀ i j k : Fin g.units.size, witnessEdge g i j → witnessEdge g j k → ¬witnessEdge g k i) ∧
  (∀ i j : Fin g.units.size, i≠j → ¬witnessEdge g i j →
    ∃ k : Fin g.units.size, witnessEdge g i k ∧ witnessEdge g k j)

theorem one_opening_graph : MaximalWitness R4Hub.hub.graph := by decide +kernel
theorem two_opening_graph : MaximalWitness R4Iter.g.graph := by decide +kernel
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.one_opening_graph
#print axioms SparseHalfSuite.ReplayBounds.two_opening_graph
