import Rigidity_RotationWeights
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
def modelKernel (i j : Fin 5) : ℝ := if linked i j then 1 else 0

theorem ideal_energy (y : Fin 5→ℝ) : energy modelKernel y=∑ j,y j*y (j+1) := by
  have roweq i : row modelKernel y i=y (i+1)+y (i+4) := by
    have e j : modelKernel i j*y j=(if j=i+1 then y j else 0)+(if j=i+4 then y j else 0) := by
      by_cases a : j=i+1 <;> by_cases b : j=i+4
      all_goals first | omega | simp [modelKernel,linked,a,b]
    simp only [row,e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  have rev : (∑ j,y j*y (j+4))=∑ j,y j*y (j+1) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change y 0*y 4+(y 1*y 0+(y 2*y 1+(y 3*y 2+y 4*y 3)))=y 0*y 1+(y 1*y 2+(y 2*y 3+(y 3*y 4+y 4*y 0)))
    ring
  unfold energy R4Rounding.cost form
  simp only [roweq,mul_add,sum_add_distrib,rev];ring

theorem rotation_quota (m r : Fin 5→ℝ) (i : Fin 5) (q : r i*m (i+1)=1/2-m i-m (i+3)) :
    let y j := m j*occupation r i j
    (∑ j,y j)=1/2 ∧ energy modelKernel y=forward m i := by
  let y (j : Fin 5) := m j*occupation r i j
  have view (d : Fin 5) : y (i+d)=m (i+d)*relative (r i) 0 d := by
    have h := translate_occupation r 0 d i
    simpa [y] using congrArg (fun z : ℝ=>m (i+d)*z) h
  have center : y i=m i := by simp [y,occupation]
  have values : y (i+1)=m (i+1)*r i ∧ y (i+2)=0 ∧ y (i+3)=m (i+3) ∧ y (i+4)=0 := by
    simp only [view];simp (config := {decide := true}) [relative]
  obtain ⟨v1,v2,v3,v4⟩ := values
  have sum := five_cycle_mass y i
  have cost := five_cycle_mass (fun j=>y j*y (j+1)) i
  have nxt (j : Fin 5) : i+j+1=i+(j+1) := add_assoc _ _ _
  simp only [nxt] at cost
  change y i*y (i+1)+y (i+1)*y (i+2)+y (i+2)*y (i+3)+y (i+3)*y (i+4)+y (i+4)*y (i+0)=_ at cost
  change (∑ j,y j)=1/2 ∧ energy modelKernel y=_
  rw [ideal_energy,←cost,←sum];simp only [add_zero,center,v1,v2,v3,v4,mul_zero,zero_mul,zero_add]
  constructor
  · linarith only [q]
  · unfold forward;linear_combination m i*q

theorem lifted_rotation {I : Type} [Fintype I] (w : V I) (hw : capacities w) (c : I→Fin 5)
    (r : Fin 5→ℝ) (i : Fin 5) (r0 : 0≤r i) (r1 : r i≤1)
    (q : r i*push c w (i+1)=1/2-push c w i-push c w (i+3)) :
    let f v := w v*occupation r i (c v)
    f∈halves w ∧ energy (fun u v=>modelKernel (c u) (c v)) f=forward (push c w) i := by
  let f v := w v*occupation r i (c v)
  have project j : push c f j=push c w j*occupation r i j := by
    unfold push;rw [sum_mul]
    apply sum_congr rfl;intro v _
    by_cases h : c v=j <;> simp [h,f]
  have quota := rotation_quota (push c w) r i q
  have mass := push_mass c f
  simp_rw [project] at mass
  have cost := push_energy c modelKernel f
  rw [funext project] at cost
  refine ⟨⟨fun v=>?_,mass.symm.trans quota.1⟩,cost.symm.trans quota.2⟩
  have box : 0≤occupation r i (c v) ∧ occupation r i (c v)≤1 := by
    unfold occupation;split_ifs <;> simp [r0,r1]
  exact ⟨mul_nonneg (hw.1 v) box.1,mul_le_of_le_one_right (hw.1 v) box.2⟩
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.ideal_energy
#print axioms SparseHalfSuite.Deletion.rotation_quota
#print axioms SparseHalfSuite.Deletion.lifted_rotation
