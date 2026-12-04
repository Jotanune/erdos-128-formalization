import Main_ColoredBatch
namespace SparseHalfSuite.ColoredCuts

/-- After the integer roundings, the first sum depends just on the unmarked
type. The second runs over every refinement of precisely that type. -/
structure DualFibre where
  base : Int
  refinements : List Int

def withinCeiling (bound : Int) (f : DualFibre) : Bool :=
  !f.refinements.isEmpty && f.refinements.all (fun r=>decide (f.base+r≤bound))

theorem fibre_ceiling {f : DualFibre} {b : Int} (ok : withinCeiling b f=true)
    {r : Int} (present : r∈f.refinements) (negative : b<0) :
    ((f.base:ℝ)+(r:ℝ))/100000000000000<0 := by
  simp only [withinCeiling,Bool.and_eq_true] at ok
  have info := ok.2
  have ie : f.base+r≤b := of_decide_eq_true (List.all_eq_true.mp info r present)
  exact div_neg_of_neg_of_pos (by exact_mod_cast ie.trans_lt negative) (by norm_num)

theorem table_ceiling {rows : List DualFibre} {bound : Int}
    (checked : rows.all (withinCeiling bound)=true) {f : DualFibre} (selected : f∈rows)
    {r : Int} (present : r∈f.refinements) (negative : bound<0) :
    ((f.base:ℝ)+(r:ℝ))/100000000000000<0 :=
  fibre_ceiling (List.all_eq_true.mp checked f selected) present negative

end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.fibre_ceiling
#print axioms SparseHalfSuite.ColoredCuts.table_ceiling
