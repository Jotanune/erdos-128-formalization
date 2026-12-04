import Main_VegaDegreeInteger

namespace SparseHalfSuite.VegaDegree.Both

private def entry (t : Array (Array Nat)) (i j : Nat) : Nat :=
  ((t[i]?.getD #[])[j]?).getD 0
def matrix : Array (Array Nat) := #[
  #[0,0,1,0,1,0,0,1,0,0,0],
  #[0,0,0,1,1,0,0,1,0,0,0],
  #[1,0,0,1,0,1,0,0,1,0,0],
  #[0,1,1,0,0,0,1,0,0,1,0],
  #[1,1,0,0,0,0,0,0,1,1,1],
  #[0,0,1,0,0,0,0,1,0,1,1],
  #[0,0,0,1,0,0,0,1,1,0,1],
  #[1,1,0,0,0,1,1,0,0,0,0],
  #[0,0,1,0,1,0,1,0,0,0,0],
  #[0,0,0,1,1,1,0,0,0,0,0],
  #[0,0,0,0,1,1,1,0,0,0,0]
]
def vertices : Array (Array Nat) := #[
  #[232,406,522,348,638,522,348,522,406,232,232],
  #[406,232,348,522,638,348,522,522,232,406,232],
  #[348,232,464,464,580,464,464,464,348,348,232],
  #[232,348,464,464,580,464,464,464,348,348,232],
  #[319,319,435,435,638,435,435,435,319,319,319],
  #[348,232,464,464,580,464,464,464,232,348,348],
  #[232,348,464,464,580,464,464,464,348,232,348],
  #[348,348,464,464,580,464,464,464,232,232,348],
  #[406,232,522,522,638,348,522,348,232,232,406],
  #[232,406,522,522,638,522,348,348,232,232,406],
  #[232,232,348,348,638,522,522,522,406,406,232]
]
def profiles : Array (Array Nat) := #[
  #[0,174,522,0,638,522,348,0,0,0,0],
  #[116,232,348,0,638,348,522,0,0,0,0],
  #[0,232,464,0,580,464,464,0,0,0,0],
  #[0,232,464,0,580,464,464,0,0,0,0],
  #[0,261,435,0,638,435,435,0,0,0,0],
  #[0,232,464,0,580,464,464,0,0,0,0],
  #[0,232,464,0,580,464,464,0,0,0,0],
  #[0,232,464,0,580,464,464,0,0,0,0],
  #[0,232,522,0,638,348,464,0,0,0,0],
  #[0,174,522,0,638,522,348,0,0,0,0],
  #[0,232,348,0,638,522,464,0,0,0,0]
]

def adj (i j : Fin 11) : Nat := entry matrix i j
def capacitiesAt (r : Fin 11) (i : Fin 11) : Nat := entry vertices r i
def halfAt (r : Fin 11) (i : Fin 11) : Nat := entry profiles r i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_polar_rows : TableHolds adj capacitiesAt halfAt 4408 3 152 := by decide

theorem physical_halves : (∀ r, capacities (scaled (capacitiesAt r) 4408)) ∧
    (∀ r, scaled (halfAt r) 4408 ∈ halves (scaled (capacitiesAt r) 4408)) ∧
    ∀ r t, R3Spectral.form (fun i j => (adj i j : ℝ))
      (scaled (halfAt r) 4408) (scaled (halfAt t) 4408)/2 ≤ (3:ℝ)/152 :=
  table_physical all_polar_rows

end SparseHalfSuite.VegaDegree.Both
#print axioms SparseHalfSuite.VegaDegree.Both.all_polar_rows
#print axioms SparseHalfSuite.VegaDegree.Both.physical_halves
