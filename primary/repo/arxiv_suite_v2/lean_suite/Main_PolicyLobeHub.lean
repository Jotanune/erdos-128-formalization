import Main_PolicyLobeEnergy
import Main_PolicyWitnessGraphs
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem hub_lobe_bill : concentratedBill R4Hub.hub.graph (initial R4Hub.hub.graph).active R4Hub.initialMode 11=true := by decide +kernel

theorem hub_lobe_concentration :
    let g:=R4Hub.hub.graph
    let U:=(initial g).active
    let a:=realWeights g U
    let H:=activeReal g U
    let K:=fullStiffness H a (image H a)
    ∃ (e : V (Fin U.size)) (lam : ℝ),form (fullMass a) e e=1 ∧ PSD (pencil K (fullMass a) lam) ∧
      (∀ i,row K e i=lam*row (fullMass a) e i) ∧ 1000000*regionalMass a e 11<regionalMass a e U.size := by
  apply concentrated_mode R4Hub.hub.graph (initial R4Hub.hub.graph).active R4Hub.initialMode 11 one_opening_graph.2.1 _ hub_lobe_bill
  decide +kernel
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.hub_lobe_bill
#print axioms SparseHalfSuite.ReplayBounds.hub_lobe_concentration
