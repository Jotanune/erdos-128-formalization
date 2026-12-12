import Inertia_TransportSwap
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def suppliers (E : I→J→Prop) [DecidableRel E] (S : Finset J) := univ.filter (fun i=>∃ k∈S,E i k)

/-- Finite weighted Hall with real, possibly zero masses. Each source row is assumed
to have an allowed target. It is enough to test the demand of every target set. -/
theorem real_hall (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J)
    (non : ∀ i,0≤a i) (covered : ∀ i,∃ j,E i j) (total : (∑ i,a i)=∑ j,b j)
    (hall : ∀ S : Finset J,(∑ j∈S,b j)≤∑ i∈suppliers E S,a i) :
    ∃ u∈Plans E a,∀ j,incoming u j=b j := by
  classical
  obtain ⟨u,plan,optimal⟩:=plans_minimize E a b non covered
  let p j:=b j-incoming u j
  have high : ∀ j,p j≤0 := by
    intro w;by_contra! h
    obtain ⟨k,_,top⟩:=exists_max_image univ p ⟨w,mem_univ w⟩
    have kp : 0<p k := h.trans_le (top w (mem_univ _))
    let S:=univ.filter (fun j=>p j=p k)
    have root : k∈S := mem_filter.mpr ⟨mem_univ _,rfl⟩
    let N:=suppliers E S
    have spend (i : I) (hi : i∈N) : (∑ j∈S,u (i,j))=a i := by
      obtain ⟨z,hz,edge⟩:=(mem_filter.mp hi).2
      have outside j (_ : j∈univ) (miss : j∉S) : u (i,j)=0 := by
        apply le_antisymm _ (plan.1 (i,j)).1
        by_contra! gt
        have bound:=maximal_deficit E a b plan optimal i j z gt edge
        change p z≤p j at bound
        rw [(mem_filter.mp hz).2] at bound
        exact miss (mem_filter.mpr ⟨mem_univ _,le_antisymm (top _ (mem_univ j)) bound⟩)
      rw [sum_subset (subset_univ S) outside,plan.2.1]
    have used : (∑ i∈N,a i)≤∑ j∈S,incoming u j := by
      calc
        _ = ∑ i∈N,∑ j∈S,u (i,j) := sum_congr rfl fun i hi=>(spend i hi).symm
        _ ≤ ∑ i,∑ j∈S,u (i,j) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sum_nonneg fun j _=>(plan.1 (i,j)).1)
        _ = _ := by unfold incoming;rw [Finset.sum_comm]
    have positive : 0<∑ j∈S,p j := sum_pos' (fun j hj=>(mem_filter.mp hj).2.symm ▸ kp.le) ⟨k,root,kp⟩
    change 0<∑ j∈S,(b j-incoming u j) at positive
    rw [sum_sub_distrib] at positive
    exact (not_lt_of_ge ((hall S).trans used)) (sub_pos.mp positive)
  have mass : (∑ j,incoming u j)=∑ j,b j := by
    unfold incoming;rw [Finset.sum_comm];simp only [plan.2.1];exact total
  have zero : (∑ j,(incoming u j-b j))=0 := by rw [sum_sub_distrib,mass,sub_self]
  refine ⟨u,plan,fun j=>sub_eq_zero.mp ?_⟩
  apply (sum_eq_zero_iff_of_nonneg _).mp zero j (mem_univ _)
  intro k _;exact sub_nonneg.mpr (sub_nonpos.mp (high k))

theorem symmetric_real_transport {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E)
    (a : V I) (non : ∀ i,0≤a i) (covered : ∀ i,∃ j,E i j)
    (hall : ∀ S : Finset I,(∑ j∈S,a j)≤∑ i∈suppliers E S,a i) :
    ∃ μ : I→I→ℝ,(∀ i j,0≤μ i j) ∧ (∀ i j,μ i j=μ j i) ∧
      (∀ i j,¬E i j → μ i j=0) ∧ ∀ i,(∑ j,μ i j)=a i := by
  obtain ⟨u,plan,col⟩:=real_hall E a a non covered rfl hall
  refine ⟨fun i j=>(u (i,j)+u (j,i))/2,fun i j=>by linarith only [(plan.1 (i,j)).1,(plan.1 (j,i)).1],fun i j=>by ring,?_,?_⟩
  · intro i j no;change (u (i,j)+u (j,i))/2=0;rw [plan.2.2 (i,j) no,plan.2.2 (j,i) (fun h=>no (sy h))];norm_num
  · intro i;change (∑ j,(u (i,j)+u (j,i))/2)=a i
    simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,plan.2.1];change (a i+incoming u i)*2⁻¹=a i;rw [col];ring
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.real_hall
#print axioms SparseHalfSuite.Transport.symmetric_real_transport

