import Main_ControlExtremaBatchData
namespace SparseHalfSuite.ControlExtrema
def fixedControl (i:Fin 60) : TableRow := fixedRows[i.val]'(by rw [fixedRows_count];exact i.isLt)
theorem group_sound {ids : List (Fin 60)} (accepted : ids.all (fun i=>(fixedControl i).accepted)=true)
    (j : Fin 60) (mem : j∈ids) : (fixedControl j).accepted=true :=
  List.all_eq_true.mp accepted j mem

theorem pivot_group_sound (c : TableRow) {ids : List c.Sites} (accepted : ids.all c.pivot=true)
    (j : c.Sites) (mem : j∈ids) : c.pivot j=true := List.all_eq_true.mp accepted j mem
end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.group_sound
#print axioms SparseHalfSuite.ControlExtrema.pivot_group_sound
