import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated001
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g0 true true ps001 6319894381 310005000000=true := by decide +kernel

theorem physical_cost : DecoyCost g0 true true ps001 (6319894381/310005000000) := by
  have g:=six_graphs g0 (by simp)
  exact decoy_cost g0 true true ps001 (by decide : 0<310005000000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated001
#print axioms SparseHalfSuite.ReplayBounds.Separated001.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated001.physical_cost
