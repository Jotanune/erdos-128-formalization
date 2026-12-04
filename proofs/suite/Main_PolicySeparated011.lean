import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated011
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill g0 true false ps011 10493649143 516675000000=true := by decide +kernel

theorem physical_cost : DecoyCost g0 true false ps011 (10493649143/516675000000) := by
  have g:=six_graphs g0 (by simp)
  exact decoy_cost g0 true false ps011 (by decide : 0<516675000000) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated011
#print axioms SparseHalfSuite.ReplayBounds.Separated011.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated011.physical_cost
