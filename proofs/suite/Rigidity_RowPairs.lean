import Main_Independence
open Finset R3Spectral
namespace SparseHalfSuite.FiniteRows
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def traceRow (E : I→I→Prop) [DecidableRel E] (A : Finset I) (i : I) := A.filter (E i)
def fibre (E : I→I→Prop) [DecidableRel E] (A r : Finset I) :=
  Aᶜ.filter (fun i=>traceRow E A i=r)

omit [Fintype I] in theorem mass_strict {w : V I} (pos : ∀ i,0<w i) {u v : Finset I} (incl : u⊆v)
    (eq : value w v≤value w u) : u=v := by
  apply Subset.antisymm incl;intro i hi
  by_contra outside
  have side : insert i u⊆v := insert_subset hi incl
  have order := sum_le_sum_of_subset_of_nonneg (f:=w) side (fun j _ _=>(pos j).le)
  rw [sum_insert outside] at order
  unfold value at eq;linarith only [order,eq,pos i]

omit [Fintype I] in theorem complementary_edge (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (tf : TriangleFree E)
    (w : V I) (pos : ∀ i,0<w i) (A : Finset I) (mass : value w A=2/5)
    (low : ∀ i∉A,1/5≤value w (traceRow E A i)) {i j : I} (oi : i∉A) (oj : j∉A) (edge : E i j) :
    traceRow E A j=A\traceRow E A i ∧ value w (traceRow E A i)=1/5 ∧ value w (traceRow E A j)=1/5 := by
  let u := traceRow E A i
  let v := traceRow E A j
  have separate : Disjoint u v := disjoint_left.mpr fun k hu hv=>tf i j k edge (mem_filter.mp hv).2 (sy (mem_filter.mp hu).2)
  have incl : u∪v⊆A := union_subset (filter_subset _ _) (filter_subset _ _)
  have cost : value w (u∪v)=value w u+value w v := sum_union separate
  have budget := sum_le_sum_of_subset_of_nonneg (f:=w) incl (fun k _ _=>(pos k).le)
  change value w (u∪v)≤value w A at budget
  have l : 1/5≤value w u := low i oi
  have r : 1/5≤value w v := low j oj
  have all := mass_strict pos incl (by linarith only [cost,mass,l,r])
  have pair : v=A\u := by
    ext k;constructor
    · intro h;exact mem_sdiff.mpr ⟨filter_subset _ _ h,fun used=>disjoint_left.mp separate used h⟩
    · intro h;obtain ⟨inside,out⟩ := mem_sdiff.mp h;rw [←all] at inside;exact (mem_union.mp inside).resolve_left out
  exact ⟨pair,by linarith only [mass,cost,l,r,budget],by linarith only [mass,cost,l,r,budget]⟩

theorem row_fibre_bound (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (tf : TriangleFree E)
    (w : V I) (A : Finset I) (stable : Independent E A)
    (maximum : ∀ t,Independent E t → value w t≤value w A)
    {r : Finset I} (sub : r⊆A) (has : r.Nonempty) : value w (fibre E A r)≤value w r := by
  obtain ⟨k,hk⟩ := has
  let U := fibre E A r
  let V := A\r
  have member {i : I} (h : i∈U) : i∉A ∧ traceRow E A i=r := by simpa [U,fibre] using h
  have shares {i : I} (h : i∈U) : E i k := (mem_filter.mp (by rw [(member h).2];exact hk : k∈traceRow E A i)).2
  have cross {i j : I} (u : i∈U) (v : j∈V) : ¬E i j := by
    intro e
    have row : j∈traceRow E A i := mem_filter.mpr ⟨(mem_sdiff.mp v).1,e⟩
    rw [(member u).2] at row;exact (mem_sdiff.mp v).2 row
  have ind : Independent E (U∪V) := by
    intro i hi j hj e
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact tf i j k e (shares b) (sy (shares a))
    · exact cross a b e
    · exact cross b a (sy e)
    · exact stable _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1 e
  have separate : Disjoint U V := disjoint_left.mpr fun _ u v=>(member u).1 (mem_sdiff.mp v).1
  have price := maximum _ ind
  unfold value at price ⊢
  rw [sum_union separate] at price
  have rest := sum_sdiff sub (f:=w)
  change _≤∑ i∈A,w i at price
  change _+_=∑ i∈A,w i at rest
  dsimp only [V,U] at price;linarith only [price,rest]
end
end SparseHalfSuite.FiniteRows
#print axioms SparseHalfSuite.FiniteRows.mass_strict
#print axioms SparseHalfSuite.FiniteRows.complementary_edge
#print axioms SparseHalfSuite.FiniteRows.row_fibre_bound
