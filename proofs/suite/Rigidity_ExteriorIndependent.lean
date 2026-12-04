import Rigidity_ExteriorDensity
import Rigidity_FiveSets
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem matrix_triangle (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) : R4Sphere.TF (matrixOf E) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    by_cases h : E i j
    · simp [matrixOf,h,sy h]
    · simp [matrixOf,h,show ¬E j i from fun e=>h (sy e)]
  · intro i j;by_cases h : E i j <;> simp [matrixOf,h]
  · intro i;simp [matrixOf,ir i]
  · intro i j k
    by_cases h : E i j <;> by_cases q : E j k
    · simp [matrixOf,h,q,tf i j k h q]
    all_goals simp [matrixOf,h,q]

theorem independent_energy (E : I→I→Prop) [DecidableRel E] (b : V I) (s : Finset I)
    (ind : Independent E s) : energy (matrixOf E) (shore b s)=0 := by
  unfold energy R4Rounding.cost form row
  have line i : shore b s i*(∑ j,matrixOf E i j*shore b s j)=0 := by
    by_cases hi : i∈s
    · have z j : matrixOf E i j*shore b s j=0 := by
        by_cases hj : j∈s
        · simp [matrixOf,ind i hi j hj]
        · simp [shore,hj]
      simp [z]
    · simp [shore,hi]
  simp [line]

theorem independent_exterior (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (b : V I) (b0 : ∀ i,0≤b i) :
    ∃ m : ℝ,0≤m ∧ m≤∑ i,b i ∧ (∀ i,row (matrixOf E) b i≤m) ∧
      ((∑ i,b i)/2≤m → energy (matrixOf E) b≤m*((∑ i,b i)-m)) := by
  classical
  let sets := (univ : Finset (Finset I)).filter (Independent E)
  have empty : (∅ : Finset I)∈sets := mem_filter.mpr ⟨mem_univ _,by simp [Independent]⟩
  obtain ⟨s,hs,maximal⟩ := exists_max_image sets (value b) ⟨∅,empty⟩
  let m := value b s
  let a := shore b s
  let c := shore b sᶜ
  have part i : a i+c i=b i := by by_cases h : i∈s <;> simp [a,c,shore,h]
  have aa : ∑ i,a i=m := by simp [a,shore,sum_ite_mem,m,value]
  have cc : ∑ i,c i=(∑ i,b i)-m := by
    have eq := congrArg (fun f : V I=>∑ i,f i) (funext part)
    change (∑ i,(a i+c i))=(∑ i,b i) at eq
    rw [sum_add_distrib,aa] at eq;linarith
  have a0 i : 0≤a i := by by_cases h : i∈s <;> simp [a,shore,h,b0 i]
  have c0 i : 0≤c i := by by_cases h : i∈s <;> simp [c,shore,h,b0 i]
  have cm := sum_nonneg (s:=univ) (fun i _=>c0 i)
  rw [cc] at cm
  refine ⟨m,aa ▸ sum_nonneg (fun i _=>a0 i),by linarith,?_,?_⟩
  · intro i
    let N := univ.filter (E i)
    have ind : Independent E N := by
      intro j hj k hk e
      exact tf i j k (mem_filter.mp hj).2 e (sy (mem_filter.mp hk).2)
    have maxN := maximal N (mem_filter.mpr ⟨mem_univ _,ind⟩)
    have convert : row (matrixOf E) b i=value b N := by
      simp [row,matrixOf,value,N,sum_filter,ite_mul]
    exact convert.le.trans maxN
  · intro heavy
    have paid := exterior_density (matrixOf E) (matrix_triangle E sy ir tf) a c a0 c0
      (independent_energy E b s (mem_filter.mp hs).2) (by rw [aa,cc];linarith)
    simpa only [part,aa,cc] using paid
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.matrix_triangle
#print axioms SparseHalfSuite.Deletion.independent_energy
#print axioms SparseHalfSuite.Deletion.independent_exterior
