import Main_WindowControlsNine
import Main_WindowControlsUniform

namespace SparseHalfSuite.CriticalControls
open Finset R3Spectral Regular FiniteCheck BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fixed_nine (s : Finset (Fin 18)) (size : s.card=9) : 10≤Subsets.edges fixedEdge s := by
  apply Subsets.sound fixedEdge 9 10 choices ∅ s
  · simp
  · decide +kernel
  · change Subsets.test fixedEdge 9 10 ∅ 0 choices=true
    exact nine_pass
  · simp
  · simp [choices]
  · exact size

theorem fixed_exact : beta (adjacency fixedGraph) (caps fixedGraph)=(5/324:ℝ) := by
  apply le_antisymm fixed_physical.1
  let adj (i j : Fin 18) := fixedGraph.adj i.val j.val
  have sy : ∀ i j,adj i j=adj j i := by decide +kernel
  have di : ∀ i,adj i i=false := by decide +kernel
  have mat : adjacency fixedGraph=realMatrix adj := by
    funext i j
    by_cases h : fixedGraph.adj i.val j.val = true <;> simp [adjacency,adjacencyQ,realMatrix,adj,h]
  have weights : caps fixedGraph=uniform (Fin 18) := by
    have qa : ∀ i : Fin 18, weight fixedGraph i=1/18 := by decide +kernel
    funext i
    rw [caps,qa]
    norm_num [uniform,orderR]
  rw [mat,weights]
  have bound:=Subsets.even_uniform_lower adj sy di (k:=9) (l:=10) (by decide)
    (fun s hs => fixed_nine s hs)
  norm_num at bound
  exact bound

#print axioms SparseHalfSuite.CriticalControls.fixed_nine
#print axioms SparseHalfSuite.CriticalControls.fixed_exact
end SparseHalfSuite.CriticalControls
