import HCProfiles

namespace HybridFiniteLift.HC

open scoped BigOperators

def unrank : (n : Nat) → Fin (Nat.factorial n) ≃ Equiv.Perm (Fin n)
  | 0 => (Equiv.ofUnique (Fin 1) (Equiv.Perm (Fin 0)))
  | n+1 => finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (unrank n)).trans Equiv.Perm.decomposeFin.symm)

def rankValue : (n : Nat) → Fin (Nat.factorial n) → Fin n → Fin n
  | 0, _, z => Fin.elim0 z
  | n+1, r, i =>
    let z : Fin (n+1) × Fin (Nat.factorial n) := finProdFinEquiv.symm r
    Fin.cases z.1 (fun j => Equiv.swap 0 z.1 (rankValue n z.2 j).succ) i

theorem unrank_apply (n : Nat) (r : Fin (Nat.factorial n)) (i : Fin n) :
    unrank n r i = rankValue n r i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let z : Fin (n+1) × Fin (Nat.factorial n) := finProdFinEquiv.symm r
    change Equiv.Perm.decomposeFin.symm (z.1, unrank n z.2) i =
      Fin.cases z.1 (fun j => Equiv.swap 0 z.1 (rankValue n z.2 j).succ) i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cases_succ,Equiv.Perm.decomposeFin_symm_apply_succ,ih]

theorem rank_sum {A : Type*} [AddCommMonoid A] (n : Nat) (f : Equiv.Perm (Fin n) → A) :
    (∑ e, f e) = ∑ r : Fin (Nat.factorial n), f (unrank n r) := (Equiv.sum_comp (unrank n) f).symm

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.unrank_apply
#print axioms HybridFiniteLift.HC.rank_sum
