import Inertia_PivotCoordinates
open Finset
namespace SparseHalfSuite.PivotCensus
noncomputable section

theorem fold_univ (f : Fin 5→ℕ) (g : ℕ→ℕ) (agree : ∀ i : Fin 5,f i=g i.val) :
    ∃ t : Fin 5,(∀ i,f i≤f t) ∧ indices.foldl (fun u j=>max u (g j)) 0=f t := by
  obtain ⟨t,_,top⟩ := exists_max_image (univ : Finset (Fin 5)) f univ_nonempty
  have above j := top j (mem_univ _)
  let m := max (max (max (max (max 0 (f 0)) (f 1)) (f 2)) (f 3)) (f 4)
  have bound : m≤f t := by dsimp [m];simp only [max_le_iff];exact ⟨⟨⟨⟨⟨Nat.zero_le _,above 0⟩,above 1⟩,above 2⟩,above 3⟩,above 4⟩
  have attained : f t≤m := by
    have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
    rcases choices with h|h|h|h|h <;> subst t <;> dsimp only [m] <;> omega
  have eq : indices.foldl (fun u j=>max u (g j)) 0=m := by
    change max (max (max (max (max 0 (g 0)) (g 1)) (g 2)) (g 3)) (g 4)=_
    exact congrArg₂ max (congrArg₂ max (congrArg₂ max (congrArg₂ max (congrArg₂ max rfl (agree 0).symm)
      (agree 1).symm) (agree 2).symm) (agree 3).symm) (agree 4).symm
  exact ⟨t,above,eq.trans (le_antisymm bound attained)⟩

theorem pivot_choice (m : Fin 5→Fin 32) (k : Fin 5) :
    ∃ (j : Fin 5) (ε : ℤ),(ε=1 ∨ ε= -1) ∧
      (∑ s,∑ t,entry m s t)+ε*(∑ s,∑ t,dir k s*(entry m s t*dir j t))≤(bill (encode m) k.val:ℤ) := by
  let r := encode m
  let a (j : ℕ) := corr dots r k.val j
  obtain ⟨j,_,eq⟩ := fold_univ (fun j=>(a j.val).natAbs) (fun j=>(a j).natAbs) (fun _=>rfl)
  let b := a j.val
  have bestEq : best r k.val=b.natAbs := eq
  have lower : (totalBits sizes r:ℤ)-(b.natAbs:ℤ)≤(bill r k.val:ℤ) := by
    unfold bill;rw [bestEq];omega
  by_cases pos : 0≤b
  · have mag : (b.natAbs:ℤ)=b := by omega 
    refine ⟨j,-1,Or.inr rfl,?_⟩
    rw [←mass_physical,←corr_physical]
    change (totalBits sizes r:ℤ)+(-1)*b≤_
    rw [mag] at lower;linarith
  · have mag : (b.natAbs:ℤ)= -b := by omega
    refine ⟨j,1,Or.inl rfl,?_⟩
    rw [←mass_physical,←corr_physical]
    change (totalBits sizes r:ℤ)+1*b≤_
    rw [mag] at lower;linarith

attribute [local irreducible] bill table indices in
theorem per_pivot {r : Rows} (h : (table dots sizes r).1≤20 ∧ (table dots sizes r).2≤7) :
    (∑ k : Fin 5,bill r k.val)≤20 ∧ ∀ k : Fin 5,bill r k.val≤7 := by
  rw [table_bills] at h
  have total : (∑ k : Fin 5,bill r k.val)=((indices.map (bill r)).sum) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change bill r 0+(bill r 1+(bill r 2+(bill r 3+bill r 4)))=(indices.map (bill r)).sum
    rw [show indices=[0,1,2,3,4] by unfold indices;rfl];simp
  obtain ⟨t,above,eq⟩ := fold_univ (fun k=>bill r k.val) (bill r) (fun _=>rfl)
  have mx : (indices.map (bill r)).foldl max 0=bill r t.val := by rw [List.foldl_map];exact eq
  exact ⟨total ▸ h.1,fun k=>(above k).trans (mx ▸ h.2)⟩
end
end SparseHalfSuite.PivotCensus
#print axioms SparseHalfSuite.PivotCensus.fold_univ
#print axioms SparseHalfSuite.PivotCensus.pivot_choice
#print axioms SparseHalfSuite.PivotCensus.per_pivot
