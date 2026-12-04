import HCTwoSlots

namespace HybridFiniteLift.HC

theorem standard_root (a : Positions) (b : Fin 7) (i : Fin 6) :
    perm8 a b (Equiv.refl _) i.succ.succ = rootSlot a b i := by
  simp only [perm8,Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.refl_apply,rootSlot]

theorem standard_left (a : Positions) (b : Fin 7) : perm8 a b (Equiv.refl _) 0 = a := by
  simp only [perm8,Equiv.Perm.decomposeFin_symm_apply_zero]

theorem standard_right (a : Positions) (b : Fin 7) : perm8 a b (Equiv.refl _) 1 = otherSlot a b := by
  change Equiv.Perm.decomposeFin.symm (a,Equiv.Perm.decomposeFin.symm (b,Equiv.refl _)) (Fin.succ 0) = _
  simp only [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.Perm.decomposeFin_symm_apply_zero,otherSlot]

theorem complement_perm (a : Positions) (b : Fin 7) (choose : Fin 6 → Positions)
    (inject : Function.Injective choose) (avoids : ∀ i, choose i ≠ a ∧ choose i ≠ otherSlot a b) :
    ∃ p : Equiv.Perm (Fin 6), ∀ i, rootSlot a b (p i) = choose i := by
  let e := perm8 a b (Equiv.refl _)
  have tail (i : Fin 6) : 2 ≤ (e.symm (choose i)).val := by
    have low0 : e.symm (choose i) ≠ 0 := by
      intro eq
      apply (avoids i).1
      calc
        choose i = e (e.symm (choose i)) := (e.apply_symm_apply _).symm
        _ = e 0 := congrArg e eq
        _ = a := standard_left a b
    have low1 : e.symm (choose i) ≠ 1 := by
      intro eq
      apply (avoids i).2
      calc
        choose i = e (e.symm (choose i)) := (e.apply_symm_apply _).symm
        _ = e 1 := congrArg e eq
        _ = otherSlot a b := standard_right a b
    have n0 : (e.symm (choose i)).val ≠ 0 := fun h => low0 (Fin.ext h)
    have n1 : (e.symm (choose i)).val ≠ 1 := fun h => low1 (Fin.ext h)
    omega
  let f (i : Fin 6) : Fin 6 := ⟨(e.symm (choose i)).val-2, by have := (e.symm (choose i)).isLt; omega⟩
  have realize (i : Fin 6) : rootSlot a b (f i) = choose i := by
    have placeEq : (f i).succ.succ = e.symm (choose i) := by
      apply Fin.ext
      change ((e.symm (choose i)).val-2)+1+1 = _
      have := tail i
      omega
    calc
      rootSlot a b (f i) = e (f i).succ.succ := (standard_root _ _ _).symm
      _ = e (e.symm (choose i)) := congrArg e placeEq
      _ = _ := e.apply_symm_apply _
  have f_inj : Function.Injective f := by
    intro i j eq
    exact inject ((realize i).symm.trans ((congrArg (rootSlot a b) eq).trans (realize j)))
  exact ⟨Equiv.ofBijective f ⟨f_inj,(Finite.injective_iff_surjective.mp f_inj)⟩,realize⟩

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.complement_perm
