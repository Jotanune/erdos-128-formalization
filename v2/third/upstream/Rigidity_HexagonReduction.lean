import Rigidity_HexagonTraps
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.FirstOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section

/-- The selected indices are consecutive around a six-cycle in the original graph.
Maximality excludes the 24 incomplete twin-pair patterns even when a witness has
repeated occurrences. -/
theorem six_witness {I : Type} {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E)
    (maxi : ∀ a b,a≠b → ¬E a b → ∃ z,E a z ∧ E b z)
    (t : Fin 12→I) (labelled : ∀ i j,j∈neighbours i ↔ E (t i) (t j))
    (exactly : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) :
    ∃ v : Fin 6→I,(∀ i j,j∈({(i+1),(i-1)} : Finset (Fin 6)) ↔ E (v i) (v j)) ∧
      ∀ x,(univ.filter (fun j=>E (v j) x)).card=2 := by
  let S (x : I):=univ.filter (fun j=>E (t j) x)
  have legal x : S x∈patternCandidates neighbours := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,exactly x⟩,?_⟩
    intro i hi;apply Finset.disjoint_left.mpr
    intro j hj nj;exact tf (t i) (t j) x ((labelled i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  have place x : ∃ k,pattern k=S x := by
    obtain ⟨k,_,eq⟩:=mem_image.mp (catalogue (legal x));exact ⟨k,eq⟩
  have separate {a b} (edge : E a b) : Disjoint (S a) (S b) := by
    apply Finset.disjoint_left.mpr
    intro j ja jb;exact tf (t j) a b (mem_filter.mp ja).2 edge (sy (mem_filter.mp jb).2)
  have same j : S (t j)=neighbours j := by
    ext k;simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun h=>(labelled j k).mpr (sy h),fun h=>sy ((labelled j k).mp h)⟩
  refine ⟨fun j=>t (representative j),fun i j=>(cycle_edges i j).trans (labelled _ _),?_⟩
  intro x;obtain ⟨i,shape⟩:=place x
  rcases certificate i with count|⟨absent,different,trap⟩
  · simpa only [shape,S,mem_filter,mem_univ,true_and] using count
  · have ne : x≠t (trapIndex i) := by
      intro eq;exact different (shape.trans (eq ▸ same (trapIndex i)))
    have no : ¬E x (t (trapIndex i)) := by
      intro h;apply absent;rw [shape];exact mem_filter.mpr ⟨mem_univ _,sy h⟩
    obtain ⟨z,xz,jz⟩:=maxi _ _ ne no
    obtain ⟨k,root⟩:=place z
    rcases trap k with left|right
    · exact False.elim (left (by rw [root,shape];exact separate (sy xz)))
    · exact False.elim (right (by rw [root,←same];exact separate (sy jz)))

theorem regular_six_witness {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (w : V I) (positive : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ S : Finset I,Independent E S → value w S≤1/3)
    (t : Fin 12→I) (labelled : ∀ i j,j∈neighbours i ↔ E (t i) (t j))
    (exactly : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) :
    ∃ v : Fin 6→I,(∀ i j,j∈({(i+1),(i-1)} : Finset (Fin 6)) ↔ E (v i) (v j)) ∧
      ∀ x,(univ.filter (fun j=>E (v j) x)).card=2 :=
  six_witness sy tf (exact_degree_maximal sy ir tf w positive reg high) t labelled exactly
end
end SparseHalfSuite.Graphon.FirstOccurrence
#print axioms SparseHalfSuite.Graphon.FirstOccurrence.six_witness
#print axioms SparseHalfSuite.Graphon.FirstOccurrence.regular_six_witness

