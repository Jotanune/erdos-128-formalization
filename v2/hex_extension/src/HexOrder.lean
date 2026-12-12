import HexRanking
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

open Cuts Regular
theorem via_order (bmrs : Crown.OrdinaryAndrasfai) (A : M I) (c : I→Fin 3) (z : I→ℝ)
    (bounds : ∀ i j,A i j∈Set.Icc (0:ℝ) 1)
    (orient : ∀ i j,0<A i j → (c j=c i+1 ∧ earlier c z i j) ∨ (c i=c j+1 ∧ earlier c z j i)) :
    OrdinaryCore A := by
  let k:=Fintype.card I+1
  let p:=imageSite c z
  have dominated (i j) : A i j ≤ Crown.andMatrix k (p i) (p j) := by
    rcases (bounds i j).1.eq_or_lt with off|on
    · rw [←off]
      unfold Crown.andMatrix
      split <;> norm_num
    have eq : Crown.cyclic k (p i).val (p j).val=true:=by
      rcases orient i j on with ⟨step,e⟩|⟨step,e⟩
      · exact oriented step e
      · have rev : Crown.cyclic k (p j).val (p i).val=true:=oriented step e
        simpa only [Crown.cyclic,or_comm] using rev
    simpa only [Crown.andMatrix,eq,if_true] using (bounds i j).2
  intro J _ _ _ F ev
  obtain ⟨s,size,cost⟩:=bmrs k (by unfold k;omega) J (p ∘ F) ev
  refine ⟨s,size,le_trans ?_ cost⟩
  have pos:=shore_nonneg (uniform_capacity (ι:=J)) s
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (pos i)
  exact sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (dominated (F i) (F j)) (pos j)

def centreColour : Fin 9→Fin 3 := ![0,0,0,1,0,0,2,0,0]
def tint (k : Fin 3) (φ : I→Fin 9) := centreColour ∘ label k ∘ φ
def inCore (k : Fin 3) (i : Fin 9) : Prop := i=first k ∨ i=last k ∨ i=core k
instance (k : Fin 3) (i : Fin 9) : Decidable (inCore k i) := by unfold inCore;infer_instance
def insideAdj (E : I→I→Prop) (φ : I→Fin 9) (k : Fin 3) (i j : I) :=
  inCore k (φ i) ∧ inCore k (φ j) ∧ E i j
instance (φ : I→Fin 9) (k : Fin 3) : DecidableRel (insideAdj E φ k) :=
  fun i j=>by unfold insideAdj;infer_instance
def innerMatrix (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (k : Fin 3) := matrixOf (insideAdj E φ k)

def height (E : I→I→Prop) [DecidableRel E] (w : V I) (φ : I→Fin 9) (k : Fin 3) (i : I) :=
  if φ i=first k then fibreField E φ w i (last k)+wing φ w k
  else if φ i=last k then fibreField E φ w i (core k)+wing φ w k
  else fibreField E φ w i (first k)+hub φ w k

omit [Fintype I] in
theorem tint_cases (k : Fin 3) (i : I) :
    (φ i=first k→tint k φ i=0) ∧ (φ i=last k→tint k φ i=1) ∧
    (φ i=core k→tint k φ i=2):=by
  exact (by decide +kernel : ∀ k j,
    (j=first k→centreColour (label k j)=0) ∧ (j=last k→centreColour (label k j)=1) ∧
     (j=core k→centreColour (label k j)=2)) k (φ i)

omit [Fintype I] in
theorem inner_bounds (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (k : Fin 3) (i j) :
    innerMatrix E φ k i j∈Set.Icc (0:ℝ) 1:=by
  unfold innerMatrix matrixOf
  split <;> exact ⟨by norm_num,by norm_num⟩

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.via_order
#print axioms SparseHalfSuite.Graphon.Third.Six.tint_cases
#print axioms SparseHalfSuite.Graphon.Third.Six.inner_bounds
