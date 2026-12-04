import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated310
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g3 false false ps310 1431506749 71820500000=true := by decide +kernel

theorem physical_cost : DecoyCost g3 false false ps310 (1431506749/71820500000) := by
  have g:=six_graphs g3 (by simp)
  exact decoy_cost g3 false false ps310 (by decide : 0<71820500000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated310
#print axioms SparseHalfSuite.ReplayBounds.Separated310.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated310.physical_cost
