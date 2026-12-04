import Main_ForestCutTransport
import Main_MarkedLottery
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts Minimum PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def edge (E : I→I→Prop) [DecidableRel E] (i j : I):Bool:=decide (E i j)

omit [Fintype I] [DecidableEq I] in
theorem edge_bit (i j : I) : bit (edge E i j)=matrixOf E i j:=by simp [bit,edge,matrixOf]

theorem duplicated (sy : Symmetric E) (w X Y π ν : V I) (p : capacities π) (v : capacities ν)
    {x y : ℝ} (xp : 0≤x) (yp : 0≤y) (ym : x+y=1) (split : ∀ i,w i=X i+Y i)
    (Xw : ∀ i,x*π i=X i) (Yw : ∀ i,y*ν i=Y i) :
    let k i j:=bit (edge E i j)
    let A:=blockGraph k k k
    let W:=mixedMass x y π ν
    beta A W=beta (matrixOf E) w ∧ energy A W=energy (matrixOf E) w := by
  intro k A W
  let f : I⊕I→I:=Sum.elim id id
  have identified : A=(fun i j=>matrixOf E (f i) (f j)):=by
    funext i j;cases i with
    | inl i => cases j with
      | inl j => exact edge_bit _ _
      | inr j => exact edge_bit _ _
    | inr i => cases j with
      | inr j => exact edge_bit _ _
      | inl j =>
        change bit (edge E j i)=matrixOf E i j
        rw [edge_bit];dsimp only [matrixOf]
        by_cases a : E i j
        · simp [a,sy a]
        · simp [a,show ¬E j i from fun h=>a (sy h)]
  have weights : push f W=w:=by
    funext i;unfold push;rw [Fintype.sum_sum_type]
    simp only [f,W,mixedMass,Sum.elim_inl,Sum.elim_inr,id_eq,Xw,Yw,sum_ite_eq',mem_univ,if_true]
    exact (split i).symm
  rw [identified,ParityModel.complete_pullback f _ (mixed_probability π ν p v xp yp ym),←push_energy f,weights]
  exact ⟨rfl,rfl⟩

omit [DecidableEq I] in
theorem pair_energy (K : M I) (w : V I) : pairSum w K=2*energy K w := by
  rw [pair_as_row];change form K w w=2*(form K w w/2);ring

omit [DecidableEq I] in
theorem row_mean (ν : V I) (i : I) : average ν (fun j=>bit (edge E i j))=row (matrixOf E) ν i := by
  apply sum_congr rfl;intro j _;change ν j*bit (edge E i j)=_;rw [edge_bit,mul_comm]

omit [DecidableEq I] in
theorem mark_energy (ν : V I) (b : I) :
    localResidual ν (edge E) (edge E) b=energy (matrixOf E) (fun j=>ν j-neighborMass (matrixOf E) ν b j) := by
  let q (j : I):=ν j-neighborMass (matrixOf E) ν b j
  have entry (i j : I) : ν i*ν j*(bit (edge E i j)*neither (edge E) b i j)=q i*(matrixOf E i j*q j) := by
    by_cases ei : E b i <;> by_cases ej : E b j <;> by_cases ij : E i j <;>
      simp [edge,bit,neither,q,neighborMass,matrixOf,ei,ej,ij]
  unfold localResidual pairSum energy R4Rounding.cost form row
  rw [Fintype.sum_prod_type];congr 1
  change (∑ i,∑ j,ν i*ν j*(_ * _))=∑ i,q i*∑ j,matrixOf E i j*q j
  simp_rw [mul_sum,entry]

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.edge_bit
#print axioms SparseHalfSuite.CheapHistorical.duplicated
#print axioms SparseHalfSuite.CheapHistorical.pair_energy
#print axioms SparseHalfSuite.CheapHistorical.row_mean
#print axioms SparseHalfSuite.CheapHistorical.mark_energy
