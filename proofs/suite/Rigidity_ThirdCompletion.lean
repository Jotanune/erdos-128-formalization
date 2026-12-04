import Rigidity_WindowPresentation
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def edgeRelation (s : Finset (I×I)) (i j : I) := (i,j)∈s
instance (s : Finset (I×I)) : DecidableRel (edgeRelation s) := fun i j=>inferInstanceAs (Decidable ((i,j)∈s))

def validExtension (E : I→I→Prop) (s : Finset (I×I)) :=
  (∀ i j,E i j → edgeRelation s i j) ∧ Symmetric (edgeRelation s) ∧
  Irreflexive (edgeRelation s) ∧ TriangleFree (edgeRelation s)

omit [DecidableEq I] in
theorem maximal_extension_edges (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) :
    ∃ s : Finset (I×I),validExtension E s ∧
      ∀ t : Finset (I×I),validExtension E t → s⊆t → t=s := by
  classical
  let base := univ.filter (fun p : I×I=>E p.1 p.2)
  have same i j : edgeRelation base i j ↔ E i j := by simp [base,edgeRelation]
  have ok : validExtension E base := ⟨fun i j=> (same i j).mpr,fun {i j} h=>(same j i).mpr (sy ((same i j).mp h)),
    fun i h=>ir i ((same i i).mp h),fun i j k h a b=>tf i j k ((same i j).mp h) ((same j k).mp a) ((same k i).mp b)⟩
  let choices := univ.filter (validExtension E)
  have member : base∈choices := by simp [choices,ok]
  obtain ⟨s,hs,maximal⟩ := exists_max_image choices Finset.card ⟨base,member⟩
  refine ⟨s,(mem_filter.mp hs).2,fun t valid sub=>?_⟩
  exact (eq_of_subset_of_card_le sub (maximal t (mem_filter.mpr ⟨mem_univ _,valid⟩))).symm

theorem finite_extension_bounds (E : I→I→Prop) [DecidableRel E] (s : Finset (I×I))
    (ok : validExtension E s) (w : V I) (law : capacities w) :
    (∀ i,row (matrixOf E) w i≤row (matrixOf (edgeRelation s)) w i) ∧
    (∀ J : Finset I,Independent (edgeRelation s) J→Independent E J) ∧
    beta (matrixOf E) w≤beta (matrixOf (edgeRelation s)) w := by
  classical
  have cmp i j : matrixOf E i j≤matrixOf (edgeRelation s) i j := by
    by_cases h : E i j
    · simp [matrixOf,h,ok.1 i j h]
    · simp [matrixOf,h];split <;> norm_num
  have degree (f : V I) (nn : ∀ i,0≤f i) (i : I) : row (matrixOf E) f i≤row (matrixOf (edgeRelation s)) f i :=
    sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (cmp i j) (nn j))
  obtain ⟨f,box,optimal,_⟩ := optimum (matrixOf (edgeRelation s)) law
  refine ⟨degree w law.1,fun J stable i hi j hj edge=>stable i hi j hj (ok.1 i j edge),?_⟩
  rw [←optimal]
  apply (beta_le law box).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (degree f (fun j=>(box.1 j).1) i) (box.1 i).1)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.maximal_extension_edges
#print axioms SparseHalfSuite.Graphon.finite_extension_bounds
