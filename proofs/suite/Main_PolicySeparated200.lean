import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated200
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g2 false true ps200 27639909 1377800000=true := by decide +kernel

theorem physical_cost : DecoyCost g2 false true ps200 (27639909/1377800000) := by
  have g:=six_graphs g2 (by simp)
  exact decoy_cost g2 false true ps200 (by decide : 0<1377800000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated200
#print axioms SparseHalfSuite.ReplayBounds.Separated200.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated200.physical_cost
