import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated100
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g1 false true ps100 1005112981 49600800000=true := by decide +kernel

theorem physical_cost : DecoyCost g1 false true ps100 (1005112981/49600800000) := by
  have g:=six_graphs g1 (by simp)
  exact decoy_cost g1 false true ps100 (by decide : 0<49600800000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated100
#print axioms SparseHalfSuite.ReplayBounds.Separated100.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated100.physical_cost
