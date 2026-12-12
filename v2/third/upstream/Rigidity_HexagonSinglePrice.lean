import Rigidity_HexagonSingleMass
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def missCore (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3) (z : I) :=
  omitted (fun i : Fibre φ (core (k+1))=>w i.val) (fun j : Fibre φ (core (k+2))=>w j.val)
    (seenFibre E φ z (core (k+1))) (seenFibre E φ z (core (k+2)))

theorem core_budget {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I) (law : capacities w)
    (reg : ∀ i,row (matrixOf E) w i=1/3) (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (k : Fin 3) (z : Fibre φ (core k)) :
    missMass E φ w k z.val+missCore E φ w k z.val=push φ w (core k) := by
  have split (j : Fin 9) : (∑ i∈(seenFibre E φ z.val j)ᶜ,w i.val)=push φ w j-fibreField E φ w z.val j := by
    have bill:=sum_add_sum_compl (seenFibre E φ z.val j) (fun i=>w i.val)
    rw [seen_price,fibre_total] at bill;linarith
  have d:=core_degree m w law reg high k z;unfold coreDegree at d
  unfold missCore omitted;rw [split,split];linarith only [d,cyclic_mass (push φ w) k]

theorem single_prices (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k)) (k : Fin 3)
    (active : RealEdge E φ k) (off₁ : ¬RealEdge E φ (k+1)) (off₂ : ¬RealEdge E φ (k+2)) :
    let l:=∑ h : Fibre φ (core k),w h.val
    missMass E φ w k (z k).val=l/2 ∧ missCore E φ w k (z k).val=l/2 := by
  intro l
  obtain ⟨i,j,e⟩:=core_pair_edge sy tf m w law pos reg high k (z k)
  have f:=local_block sy tf m w pos reg high k
  have g:=second_block sy tf m w law pos reg high z k off₁ off₂
  have left : l/2≤missMass E φ w k (z k).val:=(block_price f active (z k)).1
  have right : l/2≤missCore E φ w k (z k).val:=(block_price g ⟨i,j,e⟩ (z k)).1
  have sum:=core_budget m w law reg high k (z k)
  have eq : l=push φ w (core k):=fibre_total _ _ _
  constructor <;> linarith only [left,right,sum,eq]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.core_budget
#print axioms SparseHalfSuite.Graphon.Hexagon.single_prices

