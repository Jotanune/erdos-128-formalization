import HCTwoSlots

namespace HybridFiniteLift.HC

open scoped BigOperators

structure Profile where
  core : TFGraph (Fin 6)
  left : Fin 6 → Bool
  right : Fin 6 → Bool
  freeEdge : Bool

def profileOf (G : TFGraph Positions) (r : Fin 6 → Positions) (u v : Positions) : Profile :=
  ⟨induced G r, fun i => G.edge (r i) u, fun i => G.edge (r i) v, G.edge u v⟩

def profileTick (q : Recipe) (P : Profile) (s : Equiv.Perm (Fin 6)) : Int :=
  if mark q P.core s then
    let x := q.positiveMasks.testBit (Catalogue.pack 6 (fun i => P.left (s i)))
    let y := q.positiveMasks.testBit (Catalogue.pack 6 (fun i => P.right (s i)))
    (if P.freeEdge && (x == y) then 320000 else 0) - 29851 + (if x == y then 289664 else -289664)
  else 0

def profileTotal (q : Recipe) (P : Profile) : Int := ∑ s, profileTick q P s

def reindexProfile (P : Profile) (e : Equiv.Perm (Fin 6)) : Profile :=
  ⟨induced P.core e,P.left ∘ e,P.right ∘ e,P.freeEdge⟩

theorem profile_under_reindex (q : Recipe) (P : Profile) (e : Equiv.Perm (Fin 6)) :
    profileTotal q (reindexProfile P e) = profileTotal q P :=
  Equiv.sum_comp (Equiv.mulLeft e) (fun s => profileTick q P s)

theorem split_profiles (q : Recipe) (G : TFGraph Positions) :
    rawTotal q G = ∑ a : Positions, ∑ b : Fin 7,
      profileTotal q (profileOf G (rootSlot a b) a (otherSlot a b)) :=
  grouped q G

theorem profile_reduce (q : Recipe) (P : Profile) (orders : List (Equiv.Perm (Fin 6)))
    (covers : ∀ s : Equiv.Perm (Fin 6), mark q P.core s = true → s ∈ orders) :
    profileTotal q P = ∑ s ∈ orders.toFinset, profileTick q P s := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  have off : mark q P.core s = false := by
    cases hm : mark q P.core s
    · rfl
    · exact False.elim (hs (List.mem_toFinset.mpr (covers s hm)))
  simp [profileTick,off]

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.split_profiles
#print axioms HybridFiniteLift.HC.profile_reduce
