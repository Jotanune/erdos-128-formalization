import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated511
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g5 true false ps511 56345949 2872820000=true := by decide +kernel

theorem physical_cost : DecoyCost g5 true false ps511 (56345949/2872820000) := by
  have g:=six_graphs g5 (by simp)
  exact decoy_cost g5 true false ps511 (by decide : 0<2872820000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated511
#print axioms SparseHalfSuite.ReplayBounds.Separated511.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated511.physical_cost
