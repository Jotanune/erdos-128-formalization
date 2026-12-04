import Main_ForestMixedCertificates
namespace SparseHalfSuite.Cuts
open Forest
noncomputable section

theorem pure_index (k : ℕ) (hk : k<ForestPureAccepted.records.length) (leaf : OuterRecord)
    (contained : BoxWithin leaf.box (ForestPureAccepted.records[k]).box) : recordedTerminal leaf.box :=
  Or.inr (Or.inl ⟨_,List.getElem_mem hk,contained⟩)

theorem neighbour_index (k : ℕ) (hk : k<ForestNeighbourAccepted.records.length) (leaf : OuterRecord)
    (contained : BoxWithin leaf.box (ForestNeighbourAccepted.records[k]).1.box) : recordedTerminal leaf.box := by
  let row:=ForestNeighbourAccepted.records[k]
  have present : (row.1,row.2)∈ForestNeighbourAccepted.records := List.getElem_mem hk
  exact Or.inr (Or.inr (Or.inl ⟨row.1,row.2,present,contained⟩))
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pure_index
#print axioms SparseHalfSuite.Cuts.neighbour_index

