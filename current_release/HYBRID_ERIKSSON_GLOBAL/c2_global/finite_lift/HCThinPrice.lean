import HCBitPrice

namespace HybridFiniteLift.HC

open scoped BigOperators

def thinPrice (q : Recipe) (k u v : Nat) (e : Bool) : Int :=
  ∑ r∈(sparseList q k).toFinset, tickFromWord q q.rootCode (rankedWords.getD r.val 0) u v e

theorem physical_sparse_core (q : Recipe) (k m : Nat) (hv : Catalogue.matrixValid 6 m)
    (consistent : coreConsistent m (coreWords.getD k 0)) (ranks : ∀ r : Fin 720, rankCorrect r.val)
    (lanes : ∀ r : Fin 720, laneCorrect r.val) (matchOK : matchBook k q)
    (book : ∀ r : Fin 720, listBook k r.val) (u v : Nat) (e : Bool) :
    profileTotal q (compressedProfile m hv u v e) = thinPrice q k u v e := by
  let L := (sparseList q k).toFinset
  let P := compressedProfile m hv u v e
  have membership (r : Fin 720) : mark q P.core (unrank 6 r) = true ↔ r ∈ L := by
    simpa only [L,List.mem_toFinset] using marks_are_listed q k m hv consistent r (ranks r) (lanes r) matchOK (book r)
  calc
    profileTotal q P = ∑ r : Fin 720, profileTick q P (unrank 6 r) := rank_sum 6 _
    _ = ∑ r∈L, profileTick q P (unrank 6 r) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ off
      cases h : mark q P.core (unrank 6 r)
      · simp only [profileTick,h,Bool.false_eq_true,if_false]
      · exact False.elim (off ((membership r).mp h))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have yes : mark q (Catalogue.decode 6 m hv) (unrank 6 r) = true := (membership r).mpr hr
      have rv (i : Fin 6) : unrank 6 r i = vertex6 (rankedWords.getD r.val 0) i := by
        rw [unrank_apply]
        symm
        simpa only [Nat.mod_eq_of_lt (show r.val < 720 from r.isLt)] using ranks r i
      simp only [profileTick,yes,if_true,tickFromWord,signFor,P,compressedProfile,rv]

def chargedCell (q : Recipe) (v : Nat) : Int := thinPrice q (coreIx v).val (xMask v) (yMask v) (tailEdge v)

theorem one_thin (q : Recipe) (wd v : Nat) (hw : Catalogue.matrixValid 8 wd)
    (hv : Catalogue.matrixValid 6 (rootMatrix v)) (a : Positions) (b : Fin 7) (cell : boardOK wd v a b)
    (consistent : coreConsistent (rootMatrix v) (coreWords.getD (coreIx v).val 0))
    (ranks : ∀ r : Fin 720,rankCorrect r.val) (lanes : ∀ r : Fin 720,laneCorrect r.val)
    (mOK : matchBook (coreIx v).val q) (bOK : ∀ r : Fin 720,listBook (coreIx v).val r.val) :
    profileTotal q (profileOf (Catalogue.decode 8 wd hw) (rootSlot a b) a (otherSlot a b)) = chargedCell q v := by
  let G := Catalogue.decode 8 wd hw
  let P := profileOf G (rootSlot a b) a (otherSlot a b)
  let r := orderIx v
  have rv (i : Fin 6) : unrank 6 r i = vertex6 (rankedWords.getD r.val 0) i := by
    rw [unrank_apply]
    symm
    simpa only [Nat.mod_eq_of_lt (show r.val < 720 from r.isLt)] using ranks r i
  have same : reindexProfile P (unrank 6 r) = compressedProfile (rootMatrix v) hv (xMask v) (yMask v) (tailEdge v) := by
    apply profile_ext
    · change ∀ i j,G.edge (rootSlot a b (unrank 6 r i)) (rootSlot a b (unrank 6 r j)) = _
      simp only [rv]
      exact cell.1
    · change ∀ i,G.edge (rootSlot a b (unrank 6 r i)) a = _
      simp only [rv]
      exact cell.2.1
    · change ∀ i,G.edge (rootSlot a b (unrank 6 r i)) (otherSlot a b) = _
      simp only [rv]
      exact cell.2.2.1
    · exact cell.2.2.2
  exact (profile_under_reindex q P (unrank 6 r)).symm.trans ((congrArg (profileTotal q) same).trans
    (physical_sparse_core q _ _ hv consistent ranks lanes mOK bOK _ _ _))

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.one_thin
