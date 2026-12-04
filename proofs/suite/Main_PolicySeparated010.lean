import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated010
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g0 false false ps010 10493649143 516675000000=true := by decide +kernel

theorem physical_cost : DecoyCost g0 false false ps010 (10493649143/516675000000) := by
  have g:=six_graphs g0 (by simp)
  exact decoy_cost g0 false false ps010 (by decide : 0<516675000000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated010
#print axioms SparseHalfSuite.ReplayBounds.Separated010.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated010.physical_cost
