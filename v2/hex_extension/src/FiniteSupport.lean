import FiniteMaximal
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Finite
open Minimum PathStructure DegreeReduction Hexagon Vega Crown
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {n : ℕ}

abbrev Live (w : V I) := {i:I // 0<w i}
def restricted (w : V I) : V (Live w):=fun i=>w i

theorem on_live (law : capacities w) (a : I→ℝ) :
    (∑ i:Live w,a i*w i)=∑ i,a i*w i:=by
  apply Fintype.sum_of_injective (fun i:Live w=>i.val) Subtype.val_injective
  · intro j absent
    have hu : w j=0:=le_antisymm (le_of_not_gt fun hj=>absent ⟨⟨j,hj⟩,rfl⟩) (law.1 j)
    simp only [hu,mul_zero]
  · exact fun _=>rfl

theorem live_law (law : capacities w) : capacities (restricted w) :=by
  refine ⟨fun i=>i.property.le,?_⟩
  have a:=on_live law (fun _=>1)
  simp only [one_mul] at a
  exact a.trans law.2

theorem same_half [DecidableEq I] (law : capacities w) (A : M I) :
    beta (fun i j:Live w=>A i j) (restricted w)=beta A w:=by
  rw [ParityModel.complete_pullback (fun i:Live w=>i.val) A (live_law law)]
  have eq : push (fun i:Live w=>i.val) (restricted w)=w:=by
    funext j
    have h:=on_live law (fun i=>if i=j then 1 else 0)
    simpa [push,restricted,ite_mul] using h
  rw [eq]

theorem matrix_rise {A B:M I} (law : capacities w) (up : ∀ i j,A i j≤B i j) :
    beta A w≤beta B w:=by
  classical
  have eq : push id w=w:=by funext i;simp [push]
  have z:=hom_bound (id : I→I) (H:=B) up law
  rwa [eq] at z

theorem prepare (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (law : capacities w) :
    ∃ (G : Live w→Live w→Prop) (_ : DecidableRel G),
      Symmetric G ∧ Irreflexive G ∧ TriangleFree G ∧ MaximalTF G ∧
      (∀ i:Live w,row (matrixOf E) w i≤row (matrixOf G) (restricted w) i) ∧
      beta (matrixOf E) w≤beta (matrixOf G) (restricted w) :=by
  classical
  let R (i j : Live w):=E i j
  obtain ⟨G,up,gs,gi,gt,gm⟩:=complete (E:=R) (fun _ _ h=>sy h)
    (fun i=>ir i.val) (fun i j k=>tf i.val j.val k.val)
  letI : DecidableRel G:=Classical.decRel G
  have grows (i j : Live w) : matrixOf E i j≤matrixOf G i j:=by
    by_cases a : E i.val j.val
    · simp [matrixOf,a,up i j a]
    · unfold matrixOf
      rw [if_neg a]
      split <;> norm_num
  refine ⟨G,inferInstance,gs,gi,gt,gm,?_,?_⟩
  · intro i
    unfold row
    rw [←on_live law (matrixOf E i)]
    exact sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (grows i j) j.property.le
  · rw [←same_half law]
    exact matrix_rise (live_law law) grows

end
end SparseHalfSuite.Graphon.Third.Finite
#print axioms SparseHalfSuite.Graphon.Third.Finite.on_live
#print axioms SparseHalfSuite.Graphon.Third.Finite.live_law
#print axioms SparseHalfSuite.Graphon.Third.Finite.same_half
#print axioms SparseHalfSuite.Graphon.Third.Finite.matrix_rise
#print axioms SparseHalfSuite.Graphon.Third.Finite.prepare
