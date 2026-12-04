import Main_ForestNeighbourRecord
namespace SparseHalfSuite.ForestNeighbourRows16
open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.NeighbourExpressions
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def rows1024 : List (OuterRecord × Witness) := [
  (⟨(277/768), (185/512), (1/2), 1, (1/25), (2/47), 0, 1⟩, .quadratic (-15381525/134217728) (-14317/16777216)),
  (⟨(23/64), (139/384), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-35656515/268435456) (-483331/268435456))]
theorem rows1024_exclude : rows1024.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1026 : List (OuterRecord × Witness) := [
  (⟨(275/768), (23/64), (1/2), 1, (1/25), (2/47), 0, 1⟩, .quadratic (-17264799/134217728) (-157299/134217728)),
  (⟨(137/384), (23/64), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-19272599/134217728) (-285985/134217728))]
theorem rows1026_exclude : rows1026.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1028 : List (OuterRecord × Witness) := [
  (⟨(45/128), (17/48), 0, 1, (1/25), (2/47), 0, 1⟩, .quadratic (-23113647/134217728) (-533395/268435456)),
  (⟨(67/192), (45/128), 0, 1, (1/25), (2/47), 0, 1⟩, .quadratic (-48595641/268435456) (-665227/268435456))]
theorem rows1028_exclude : rows1028.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1030 : List (OuterRecord × Witness) := [
  (⟨(137/384), (275/768), (1/2), 1, (1/25), (2/47), 0, 1⟩, .quadratic (-36151525/268435456) (-389589/268435456)),
  (⟨(17/48), (137/384), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-20714623/134217728) (-328209/134217728))]
theorem rows1030_exclude : rows1030.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1032 : List (OuterRecord × Witness) := [
  (⟨(17/48), (137/384), (1/2), 1, (1/25), (2/47), 0, 1⟩, .quadratic (-20200901/134217728) (-200481/134217728))]
theorem rows1032_exclude : rows1032.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

end SparseHalfSuite.ForestNeighbourRows16
#print axioms SparseHalfSuite.ForestNeighbourRows16.rows1024_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows16.rows1026_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows16.rows1028_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows16.rows1030_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows16.rows1032_exclude
