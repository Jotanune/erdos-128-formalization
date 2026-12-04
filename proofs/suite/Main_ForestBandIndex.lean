import Main_ForestBandCertificates
namespace SparseHalfSuite.Cuts
open Forest
noncomputable section

theorem band_pure_index (k : ℕ) (hk : k<ForestPureAccepted.records.length) (leaf : OuterRecord)
    (contained : BoxWithin leaf.box (ForestPureAccepted.records[k]).box) : BandTerminal leaf.box :=
  Or.inr (Or.inl ⟨_,List.getElem_mem hk,contained⟩)

theorem band_neighbour_index (k : ℕ) (hk : k<ForestNeighbourBandAccepted.records.length) (leaf : OuterRecord)
    (contained : BoxWithin leaf.box (ForestNeighbourBandAccepted.records[k]).1.box) : BandTerminal leaf.box := by
  let row:=ForestNeighbourBandAccepted.records[k]
  have present : (row.1,row.2)∈ForestNeighbourBandAccepted.records := List.getElem_mem hk
  exact Or.inr (Or.inr ⟨row.1,row.2,present,contained⟩)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.band_pure_index
#print axioms SparseHalfSuite.Cuts.band_neighbour_index

