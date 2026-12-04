import Rigidity_ChvatalPatterns
import Rigidity_ChvatalSupports
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
open Minimum PathStructure DegreeReduction
noncomputable section

/-- Only neighbours of actual occurrences are used in the map to patterns.
A vertex may occur twice. The degree lower bounds are imposed on the
positive pattern classes; empty classes impose no additional constraint. -/
theorem occurrence_bound {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (t : Fin 12→I)
    (labelled : ∀ i j,j∈near i ↔ E (t i) (t j))
    (exactly : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4)
    (w : V I) (law : capacities w) (positive : ∀ i,0<w i) (low : ∀ i,1/3≤row (matrixOf E) w i) :
    beta (matrixOf E) w≤23/1152 := by
  let S (x : I):=univ.filter (fun j=>E (t j) x)
  have legal x : S x∈Graphon.patternCandidates near := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,exactly x⟩,?_⟩
    intro i hi;apply Finset.disjoint_left.mpr
    intro j hj nj;exact tf (t i) (t j) x ((labelled i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  have place x : ∃ k,pattern k=S x := by
    obtain ⟨k,_,eq⟩:=mem_image.mp (full_catalogue (legal x));exact ⟨k,eq⟩
  choose φ shape using place
  let A:=matrixOf E
  let H:=massMatrix graph
  have hom i j : A i j≤H (φ i) (φ j) := by
    by_cases edge : E i j
    · have apart : Disjoint (pattern (φ i)) (pattern (φ j)) := by
        rw [shape,shape];apply Finset.disjoint_left.mpr
        intro a hi hj;exact tf (t a) i j (mem_filter.mp hi).2 edge (sy (mem_filter.mp hj).2)
      simp [A,H,matrixOf,graph,massMatrix,edge,apart]
    · simp [A,H,matrixOf,massMatrix,edge];split_ifs <;> norm_num
  have rooted i : φ (t i)=baseLabel i := by
    apply pattern_labels.1;rw [shape,pattern_labels.2]
    ext j;change j∈univ.filter (fun j=>E (t j) (t i)) ↔ j∈near i
    simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>(labelled i j).mpr (sy h),fun h=>sy ((labelled i j).mp h)⟩
  have mass x : 0<push φ w (φ x) := by
    apply (positive x).trans_le
    have bill:=single_le_sum (s:=univ) (f:=fun i=>if φ i=φ x then w i else 0)
      (fun i _=>by change 0 ≤ (if φ i = φ x then w i else 0); split_ifs <;> first | exact law.1 _ | rfl) (mem_univ x)
    simpa only [if_pos rfl,push] using bill
  apply (hom_bound φ hom law).trans
  apply cost_all_supports _ (push_capacity φ law)
  · intro j hj
    have in0 : j∈active 0:=mem_union_left _ hj
    obtain ⟨i,rfl⟩:=(base_labelled.2.1 j).mp in0
    rw [←rooted];exact mass _
  · intro k pk
    have hit : ∃ i,φ i=k := by
      by_contra! h;simp [push,h] at pk
    obtain ⟨i,rfl⟩:=hit
    have bill:=push_test φ w (H (φ i))
    have cap:=sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_right (hom i j) (law.1 j))
    have exactField : row H (push φ w) (φ i)=∑ j,H (φ i) (φ j)*w j := by simpa only [row,mul_comm] using bill
    exact exactField.symm ▸ (low i).trans cap
end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.occurrence_bound
