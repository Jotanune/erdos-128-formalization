import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated400
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g4 false true ps400 102922999 5745640000=true := by decide +kernel

theorem physical_cost : DecoyCost g4 false true ps400 (102922999/5745640000) := by
  have g:=six_graphs g4 (by simp)
  exact decoy_cost g4 false true ps400 (by decide : 0<5745640000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated400
#print axioms SparseHalfSuite.ReplayBounds.Separated400.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated400.physical_cost
