import HCSparse
import Mathlib.GroupTheory.Perm.Fin

namespace HybridFiniteLift.HC

open scoped BigOperators

def rotate : Equiv.Perm Positions := orderOf 2353946 11641406 (by decide) (by decide)

theorem rotatedRoot : ∀ i : Fin 6, rotate (slots (.inl i)) = i.succ.succ := by decide
theorem rotatedTail₀ : rotate (slots (.inr (.inl 0))) = 0 := by decide
theorem rotatedTail₁ : rotate (slots (.inr (.inr 0))) = 1 := by decide

def perm8 (a : Positions) (b : Fin 7) (s : Equiv.Perm (Fin 6)) : Equiv.Perm Positions :=
  Equiv.Perm.decomposeFin.symm (a,Equiv.Perm.decomposeFin.symm (b,s))

theorem all_orders (f : Equiv.Perm Positions → Int) :
    (∑ p, f p) = ∑ a : Positions, ∑ b : Fin 7, ∑ s : Equiv.Perm (Fin 6), f (perm8 a b s) := by
  calc
    _ = ∑ z : Positions × Equiv.Perm (Fin 7), f (Equiv.Perm.decomposeFin.symm z) :=
      (Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      let g (t : Equiv.Perm (Fin 7)) := f (Equiv.Perm.decomposeFin.symm (a,t))
      change (∑ t, g t) = _
      calc
        _ = ∑ z : Fin 7 × Equiv.Perm (Fin 6), g (Equiv.Perm.decomposeFin.symm z) :=
          (Equiv.sum_comp Equiv.Perm.decomposeFin.symm g).symm
        _ = _ := Fintype.sum_prod_type _

def rootSlot (a : Positions) (b : Fin 7) (i : Fin 6) : Positions :=
  Equiv.swap 0 a ((Equiv.swap 0 b i.succ).succ)

def otherSlot (a : Positions) (b : Fin 7) : Positions := Equiv.swap 0 a b.succ

def assemble (r : Fin 6 → Positions) (v t : Positions) (s : Equiv.Perm (Fin 6)) : Slots → Positions :=
  Sum.elim (fun j => r (s j)) (Sum.elim (fun _ => v) (fun _ => t))

theorem placement (a : Positions) (b : Fin 7) (s : Equiv.Perm (Fin 6)) :
    (fun j => perm8 a b s (rotate (slots j))) = assemble (rootSlot a b) a (otherSlot a b) s := by
  funext j
  cases j with
  | inl i => simp only [rotatedRoot,perm8,Equiv.Perm.decomposeFin_symm_apply_succ,assemble,Sum.elim_inl,rootSlot]
  | inr z =>
    cases z with
    | inl i =>
      have h := Subsingleton.elim i (0:Fin 1)
      subst i
      simp only [rotatedTail₀,perm8,Equiv.Perm.decomposeFin_symm_apply_zero,assemble,Sum.elim_inr,Sum.elim_inl]
    | inr i =>
      have h := Subsingleton.elim i (0:Fin 1)
      subst i
      rw [rotatedTail₁]
      change Equiv.Perm.decomposeFin.symm (a,Equiv.Perm.decomposeFin.symm (b,s)) (Fin.succ 0) = _
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.Perm.decomposeFin_symm_apply_zero]
      rfl

theorem grouped (q : Recipe) (G : TFGraph Positions) :
    rawTotal q G = ∑ a : Positions, ∑ b : Fin 7, ∑ s : Equiv.Perm (Fin 6),
       tick q G (assemble (rootSlot a b) a (otherSlot a b) s) := by
  let f (p : Equiv.Perm Positions) := tick q G (fun j => p (slots j))
  calc
    rawTotal q G = ∑ p : Equiv.Perm Positions, f (p*rotate) := (Equiv.sum_comp (Equiv.mulRight rotate) f).symm
    _ = _ := by
      rw [all_orders (fun p => f (p*rotate))]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro s _
      exact congrArg (tick q G) (placement a b s)

theorem change_root_order (q : Recipe) (G : TFGraph Positions) (r : Fin 6 → Positions)
    (v t : Positions) (u : Equiv.Perm (Fin 6)) :
    (∑ s : Equiv.Perm (Fin 6), tick q G (assemble (fun i => r (u i)) v t s)) =
      ∑ s : Equiv.Perm (Fin 6), tick q G (assemble r v t s) :=
  Equiv.sum_comp (Equiv.mulLeft u) (fun s => tick q G (assemble r v t s))

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.grouped
#print axioms HybridFiniteLift.HC.change_root_order
