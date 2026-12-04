import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated300
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g3 false true ps300 647153599 35910250000=true := by decide +kernel

theorem physical_cost : DecoyCost g3 false true ps300 (647153599/35910250000) := by
  have g:=six_graphs g3 (by simp)
  exact decoy_cost g3 false true ps300 (by decide : 0<35910250000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated300
#print axioms SparseHalfSuite.ReplayBounds.Separated300.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated300.physical_cost
