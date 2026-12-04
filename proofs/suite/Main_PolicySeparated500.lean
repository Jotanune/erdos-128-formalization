import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated500
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g5 false true ps500 25472799 1436410000=true := by decide +kernel

theorem physical_cost : DecoyCost g5 false true ps500 (25472799/1436410000) := by
  have g:=six_graphs g5 (by simp)
  exact decoy_cost g5 false true ps500 (by decide : 0<1436410000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated500
#print axioms SparseHalfSuite.ReplayBounds.Separated500.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated500.physical_cost
