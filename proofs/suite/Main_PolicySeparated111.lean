import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated111
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g1 true false ps111 1668904943 82668000000=true := by decide +kernel

theorem physical_cost : DecoyCost g1 true false ps111 (1668904943/82668000000) := by
  have g:=six_graphs g1 (by simp)
  exact decoy_cost g1 true false ps111 (by decide : 0<82668000000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated111
#print axioms SparseHalfSuite.ReplayBounds.Separated111.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated111.physical_cost
