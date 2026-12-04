import Rigidity_RowPairs
import Rigidity_FourCells
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.FiniteRows
open Minimum PathStructure DegreeReduction Pairs
noncomputable section

/-- Two selected independent exterior classes, four trace cells, and the unused vertices. -/
def priceEdge (i j : Fin 7) : Prop := i=6 ∨ j=6 ∨
  (i=0 ∧ (j=3 ∨ j=5)) ∨ (j=0 ∧ (i=3 ∨ i=5)) ∨ (i=1 ∧ (j=4 ∨ j=5)) ∨ (j=1 ∧ (i=4 ∨ i=5))
instance : DecidableRel priceEdge := fun i j=>inferInstanceAs (Decidable (i=6 ∨ j=6 ∨ (i=0 ∧ (j=3 ∨ j=5)) ∨ (j=0 ∧ (i=3 ∨ i=5)) ∨ (i=1 ∧ (j=4 ∨ j=5)) ∨ (j=1 ∧ (i=4 ∨ i=5))))
def purchase (u v f a b t : ℝ) : Fin 7→ℝ := ![u,v,f,a,b,t,0]

theorem purchase_energy (u v f a b t : ℝ) : energy (matrixOf priceEdge) (purchase u v f a b t)=u*(a+t)+v*(b+t) := by
  unfold energy R4Rounding.cost form row
  simp [Fin.sum_univ_succ,purchase,priceEdge,matrixOf,Fin.reduceFinMk];ring

variable {I : Type} [Fintype I]

theorem four_cell_bills (E : I→I→Prop) [DecidableRel E] (w : V I) (hw : capacities w) (classify : I→Fin 7)
    (dom : ∀ i j,E i j → priceEdge (classify i) (classify j))
    {u v z h : ℝ} (masses : ∀ k : Fin 6,push classify w k.castSucc=(![u,v,z,h,h,z]:Fin 6→ℝ) k)
    (bad : 1/50≤beta (matrixOf E) w) : Bills u v z h := by
  intro f a b t f0 fz a0 ah b0 bh t0 tz quota
  have pm := push_capacity classify hw
  have um : push classify w 0=u := masses 0
  have vm : push classify w 1=v := masses 1
  let F := purchase u v f a b t
  have fits : F∈halves (push classify w) := by
    refine ⟨?_,?_⟩
    · intro k;fin_cases k
      all_goals first | exact ⟨le_rfl,pm.1 6⟩ | skip
      all_goals first
        | exact ⟨(pm.1 0).trans_eq um,um.symm.le⟩
        | exact ⟨(pm.1 1).trans_eq vm,vm.symm.le⟩
        | exact ⟨f0,fz.trans_eq (masses 2).symm⟩
        | exact ⟨a0,ah.trans_eq (masses 3).symm⟩
        | exact ⟨b0,bh.trans_eq (masses 4).symm⟩
        | exact ⟨t0,tz.trans_eq (masses 5).symm⟩
    · simpa [F,purchase,Fin.sum_univ_succ,add_assoc] using quota
  have hom i j : matrixOf E i j≤matrixOf priceEdge (classify i) (classify j) := by
    by_cases edge : E i j
    · simp [matrixOf,edge,dom i j edge]
    · simp only [matrixOf,if_neg edge];split <;> norm_num
  obtain ⟨g,good,_,payment⟩ := lift_half classify hom hw fits
  exact bad.trans ((beta_le hw good).trans (payment.trans_eq (purchase_energy ..)))
end
end SparseHalfSuite.FiniteRows
#print axioms SparseHalfSuite.FiniteRows.purchase_energy
#print axioms SparseHalfSuite.FiniteRows.four_cell_bills
