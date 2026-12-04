import Main_WitnessSiteData2
import Main_WitnessSiteNetwork
namespace SparseHalfSuite.OneSite.Leaf2
open BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def accepts : Bool :=
  lawOK data && data.sites.length==9 && positions data==8 && data.nrows==57 &&
    (data.sites.map monomials)==tableControls && (totals data)==tableSlacks &&
    rowOK data && flowOK data && physicalOK data && cutsOK data && decide (Saturates data)
theorem verified : accepts = true := by decide +kernel

theorem feasible : data.sites.length=9 ∧ positions data=8 ∧ data.nrows=57 ∧
    lawOK data=true ∧ flowOK data=true ∧ physicalOK data=true ∧ (totals data).length=57 ∧
    (∀ z∈totals data, 0≤z) ∧ (∀ mask<2^data.sites.length, 0≤cutSlack (demands data) (capacities data) mask) ∧
    Saturates data ∧ (∀ S : Finset (Fin data.sites.length), ∑ i∈S, siteDemand data i ≤
      ∑ j, min (siteDemand data j) (∑ i∈S, siteCapacity data i j)) := by
  have success := verified
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at success
  rcases success with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨law,hS⟩,hP⟩,hR⟩,_⟩,_⟩,rowsOk⟩,flow⟩,physical⟩,cuts⟩,sat⟩
  have rowsProof := all_row_slacks rowsOk
  exact ⟨hS,hP,hR,law,flow,physical,rowsProof.1.trans hR,rowsProof.2,all_transport_cuts cuts,sat,hall sat⟩
#print axioms SparseHalfSuite.OneSite.Leaf2.verified
#print axioms SparseHalfSuite.OneSite.Leaf2.feasible
end SparseHalfSuite.OneSite.Leaf2
