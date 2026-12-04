import Rigidity_TraceHost
open Finset R3Spectral
namespace SparseHalfSuite.FiniteRows
open Minimum PathStructure DegreeReduction Pairs
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem trace_cells (w : V I) {A r s : Finset I} (ra : r⊆A) (sa : s⊆A)
    (total : value w A=2/5) (rm : value w r=1/5) (sm : value w s=1/5) :
    value w (A\(r∪s))=value w (r∩s) ∧ value w (r\s)=value w (s\r) ∧
    value w (r∩s)+value w (r\s)=1/5 := by
  have re : r\(r∩s)=r\s := by ext i;simp
  have se : s\(r∩s)=s\r := by ext i;simp
  have first := sum_sdiff (show r∩s⊆r from inter_subset_left) (f:=w)
  have second := sum_sdiff (show r∩s⊆s from inter_subset_right) (f:=w)
  rw [re] at first;rw [se] at second
  have wide := sum_sdiff (union_subset ra sa) (f:=w)
  have add : value w (r∪s)+value w (r∩s)=value w r+value w s := sum_union_inter
  unfold value at *;exact ⟨by linarith only [wide,add,total,rm,sm],by linarith only [first,second,rm,sm],by linarith only [first,rm]⟩

theorem exterior_alternative (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (w : V I) (hw : capacities w) (A P Q r s : Finset I) (stable : Independent E A)
    (maximum : ∀ t,Independent E t → value w t≤value w A) (outer : Independent E (P∪Q))
    (p : ∀ i∈P,traceRow E A i=r) (q : ∀ i∈Q,traceRow E A i=s)
    (ap : Disjoint A P) (aq : Disjoint A Q) (pq : Disjoint P Q) (ra : r⊆A) (sa : s⊆A)
    (total : value w A=2/5) (rm : value w r=1/5) (sm : value w s=1/5)
    (bad : 1/50≤beta (matrixOf E) w) (diagonal : 1/10≤value w (r∩s)) :
    value w P+value w Q≤1/5 := by
  obtain ⟨eq,side,size⟩ := trace_cells w ra sa total rm sm
  let z := value w (r∩s)
  let h := value w (r\s)
  let U := P∪Q
  let F := A\(r∪s)
  have mixed i j (oi : i∈U) (fj : j∈F) : ¬ E i j := by
    intro e
    have row : j∈traceRow E A i := mem_filter.mpr ⟨(mem_sdiff.mp fj).1,e⟩
    have out := (mem_sdiff.mp fj).2
    rcases mem_union.mp oi with pi|qi
    · rw [p _ pi] at row;exact out (mem_union_left _ row)
    · rw [q _ qi] at row;exact out (mem_union_right _ row)
  have free : Independent E (U∪F) := by
    intro i hi j hj e
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact outer _ a _ b e
    · exact mixed i j a b e
    · exact mixed j i b a (sy e)
    · exact stable _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1 e
  have dis : Disjoint U F := by
    apply disjoint_left.mpr;intro i x y
    have ai := (mem_sdiff.mp y).1
    exact (mem_union.mp x).elim (fun hi=>disjoint_left.mp ap ai hi) (fun hi=>disjoint_left.mp aq ai hi)
  have bill := maximum _ free
  change (∑ i∈U∪F,w i)≤value w A at bill
  rw [sum_union dis,show U=P∪Q from rfl,sum_union pq,total] at bill
  have mass := label_masses w A P Q r s ap aq pq ra sa
  have nums : ∀ k : Fin 6,push (label A P Q r s) w k.castSucc=(![value w P,value w Q,z,h,h,z]:Fin 6→ℝ) k := by
    intro k;rw [mass,eq,←side]
  have purchase := four_cell_bills E w hw _ (label_hom E sy A P Q r s stable outer p q) nums bad
  apply purchase_mass diagonal size (sum_nonneg (fun i _=>hw.1 i)) _ purchase
  change value w P+value w Q+z≤2/5
  change value w P+value w Q+value w (A\(r∪s))≤2/5 at bill
  rwa [eq] at bill
end
end SparseHalfSuite.FiniteRows
#print axioms SparseHalfSuite.FiniteRows.trace_cells
#print axioms SparseHalfSuite.FiniteRows.exterior_alternative
