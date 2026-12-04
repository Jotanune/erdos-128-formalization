import Rigidity_PatternDeletion
open Finset
namespace SparseHalfSuite.Graphon.CoverBudget
variable {J : Type} [LinearOrder J]

theorem palette_count {a b : J} {C : Finset J} (ab : a≠b) (ac : a∉C) (bc : b∉C)
    (X : Finset J) :
    let P:=insert a (insert b C)
    (palette a b C X).card+1+(if P⊆X then 1 else 0)=
        (X∩P).card+(if Disjoint X P then 1 else 0) := by
  intro P
  have asmall : a∉X∩C := fun h=>ac (mem_inter.mp h).2
  have bsmall : b∉X∩C := fun h=>bc (mem_inter.mp h).2
  have aa : a∉insert b (X∩C) := by simp [ab,asmall]
  by_cases ax : a∈X <;> by_cases bx : b∈X
  · have nd : ¬Disjoint X P := fun h=>Finset.disjoint_left.mp h ax (mem_insert_self _ _)
    have core : C⊆X∩C ↔ C⊆X := ⟨fun h=>h.trans inter_subset_left,fun h j hj=>mem_inter.mpr ⟨h hj,hj⟩⟩
    have parts : X∩P=insert a (insert b (X∩C)) := by
      simp only [P,inter_insert_of_mem ax,inter_insert_of_mem bx]
    rw [parts,card_insert_of_notMem aa,card_insert_of_notMem bsmall,if_neg nd]
    by_cases inside : C⊆X
    · have full : P⊆X := insert_subset ax (insert_subset bx inside)
      simp [palette,ax,bx,enlarge,sdiff_nonempty,core,inside,full]
    · have miss := Finset.sdiff_nonempty.mpr (fun sub=>inside (core.mp sub))
      have fresh := (mem_sdiff.mp ((C \ (X∩C)).min'_mem miss)).2
      have nfull : ¬P⊆X := fun h=>inside ((subset_insert _ _).trans ((subset_insert _ _).trans h))
      simp only [palette,ax,bx,and_self,if_true,enlarge,dif_pos miss,card_insert_of_notMem fresh,if_neg nfull,add_zero]
  · have nd : ¬Disjoint X P := fun h=>Finset.disjoint_left.mp h ax (mem_insert_self _ _)
    have nf : ¬P⊆X := fun h=>bx (h (mem_insert_of_mem (mem_insert_self _ _)))
    simp [palette,ax,bx,nd,nf,P,inter_insert_of_mem ax,inter_insert_of_notMem bx,asmall]
  · have nd : ¬Disjoint X P := fun h=>Finset.disjoint_left.mp h bx (mem_insert_of_mem (mem_insert_self _ _))
    have nf : ¬P⊆X := fun h=>ax (h (mem_insert_self _ _))
    simp [palette,ax,bx,nd,nf,P,inter_insert_of_notMem ax,inter_insert_of_mem bx,bsmall]
  · have nf : ¬P⊆X := fun h=>ax (h (mem_insert_self _ _))
    have parts : X∩P=X∩C := by simp [P,inter_insert_of_notMem ax,inter_insert_of_notMem bx]
    simp only [if_neg nf,Finset.disjoint_iff_inter_eq_empty,parts]
    by_cases ne : (X∩C).Nonempty
    · have ps := Finset.card_pos.mpr ne
      simp [palette,ax,bx,trim,ne,ne.ne_empty,card_erase_of_mem ((X∩C).min'_mem ne)]
    · simp [palette,ax,bx,trim,ne,Finset.not_nonempty_iff_eq_empty.mp ne]
end SparseHalfSuite.Graphon.CoverBudget
#print axioms SparseHalfSuite.Graphon.CoverBudget.palette_count
