import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated210
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g2 false false ps210 137681181 6889000000=true := by decide +kernel

theorem physical_cost : DecoyCost g2 false false ps210 (137681181/6889000000) := by
  have g:=six_graphs g2 (by simp)
  exact decoy_cost g2 false false ps210 (by decide : 0<6889000000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated210
#print axioms SparseHalfSuite.ReplayBounds.Separated210.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated210.physical_cost
