import Main_CompletionStop
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

/-- Remove the independent expensive part and choose exactly the prescribed exterior mass. -/
theorem exterior_pool (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (A B : Finset I) (maximal : ∀ S,Independent E S→value w S≤value w A)
    (aHalf : value w A<1/2) (bHalf : value w B<1/2)
    (stop : ∀ i∉B,1/2-value w A<row (matrixOf E) (shore w B) i) :
    ∃ D : V I,(∀ i,0≤D i ∧ shore w B i+D i≤w i) ∧ (∑ i,D i)=1-value w A-value w B ∧
      ∀ i,0<D i → 1/2-value w A<row (matrixOf E) (shore w B) i ∧
                    row (matrixOf E) (shore w B) i≤value w B/2 := by
  classical
  let M := matrixOf E
  let C := Bᶜ.filter (fun i=>value w B/2<row M (shore w B) i)
  let L := (B∪C)ᶜ
  have sm : (∑ i,shore w B i)=value w B := by simp [shore,value]
  have tr := Deletion.matrix_triangle E sy ir tf
  have bs : Disjoint B C := disjoint_left.mpr fun i hi hc=>mem_compl.mp (mem_filter.mp hc).1 hi
  have ind : Independent E C := by
    intro i hi j hj edge
    have e : M i j=1 := by simp [M,matrixOf,edge]
    have bound := Deletion.edge_mass M tr (shore w B) (shore_nonneg hw _) e
    rw [sm] at bound
    linarith only [bound,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  have mass := maximal C ind
  have all : value w B+value w C+value w L=1 := by
    unfold value;rw [←sum_union bs];exact (sum_add_sum_compl _ _).trans hw.2
  let m := 1-value w A-value w B
  have pos : 0<m := by dsimp [m];linarith
  have haveL : m≤value w L := by dsimp [m];linarith only [all,mass]
  let q := m/value w L
  have lp := pos.trans_le haveL
  have q0 : 0≤q := div_nonneg pos.le lp.le
  have q1 : q≤1 := (div_le_one lp).mpr haveL
  let D (i : I) := q*shore w L i
  refine ⟨D,?_,?_,?_⟩
  · intro i
    refine ⟨mul_nonneg q0 (shore_nonneg hw _ _),?_⟩
    by_cases ls : i∈L
    · have nb : i∉B := fun h=>mem_compl.mp ls (mem_union_left _ h)
      simpa only [D,shore,if_pos ls,if_neg nb,zero_add] using
        (mul_le_of_le_one_left (hw.1 i) q1 : q*w i≤w i)
    · simp only [D,shore,if_neg ls,mul_zero,add_zero];split <;> first | exact le_rfl | exact hw.1 i
  · change (∑ i,q*shore w L i)=m
    rw [←mul_sum,show (∑ i,shore w L i)=value w L by simp [shore,value]]
    exact div_mul_cancel₀ _ lp.ne'
  · intro i positive
    have ls : i∈L := by by_contra neg;simp [D,shore,neg] at positive
    have out := mem_compl.mp ls
    have nb : i∉B := fun h=>out (mem_union_left _ h)
    refine ⟨stop i nb,le_of_not_gt (fun h=>out (mem_union_right _
      (show i∈C from mem_filter.mpr ⟨mem_compl.mpr nb,h⟩)))⟩
end
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.exterior_pool

