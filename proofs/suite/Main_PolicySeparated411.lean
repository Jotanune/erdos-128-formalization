import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated411
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g4 true false ps411 227666149 11491280000=true := by decide +kernel

theorem physical_cost : DecoyCost g4 true false ps411 (227666149/11491280000) := by
  have g:=six_graphs g4 (by simp)
  exact decoy_cost g4 true false ps411 (by decide : 0<11491280000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated411
#print axioms SparseHalfSuite.ReplayBounds.Separated411.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated411.physical_cost
