import Main_ForestFrozenTable
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def markedIntervals (lo : ℚ) : List Slab → List (ℚ × Slab)
  | [] => []
  | g::gs => (lo,g)::markedIntervals g.endAt gs

def portions {α : Type} (width : ℕ) : ℕ → List α → List (List α)
  | 0, xs => [xs]
  | k+1, xs => xs.take width :: portions width k (xs.drop width)

theorem portions_join {α : Type} (width k : ℕ) (xs : List α) :
    (portions width k xs).flatten=xs := by
  induction k generalizing xs with
  | zero=>simp [portions]
  | succ k h=>simp [portions,h]

theorem portions_count {α : Type} (width k : ℕ) (xs : List α) :
    (portions width k xs).length=k+1 := by
  induction k generalizing xs with
  | zero=>rfl
  | succ k h=>simp [portions,h]

theorem walk_from_marked (accept : ℚ→Slab→Bool) (top lo : ℚ) (gs : List Slab)
    (reaches : ∃ g∈gs,top≤g.endAt)
    (checks : ∀ q∈markedIntervals lo gs,accept q.1 q.2=true) :
    walkSlabs accept top lo gs=true := by
  induction gs generalizing lo with
  | nil=>simp at reaches
  | cons g gs ih=>
    have h:=checks (lo,g) (by simp [markedIntervals])
    simp only [walkSlabs,h,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    by_cases reach : top≤g.endAt
    · exact Or.inl reach
    · apply Or.inr
      apply ih g.endAt
      · obtain ⟨v,hv,up⟩:=reaches
        rcases List.mem_cons.mp hv with eq|tail
        · exact False.elim (reach (eq ▸ up))
        · exact ⟨v,tail,up⟩
      · intro q hq
        exact checks q (List.mem_cons_of_mem _ hq)

theorem pass_all_portions {α : Type} (f : α→Bool) (xs : List α) (w k : ℕ)
    (pass : ∀ j : Fin (k+1),((portions w k xs)[j.val]?).any (fun chunk=>chunk.all f)=true) :
    ∀ q∈xs,f q=true := by
  intro q h
  rw [←portions_join w k xs] at h
  obtain ⟨chunk,member,inside⟩:=List.mem_flatten.mp h
  obtain ⟨j,hj,atj⟩:=List.mem_iff_getElem.mp member
  have bound : j<k+1 := by simpa only [portions_count] using hj
  have good:=pass ⟨j,bound⟩
  rw [List.getElem?_eq_getElem hj,atj] at good
  exact List.all_eq_true.mp good q inside

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.portions_join
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.portions_count
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.walk_from_marked
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.pass_all_portions
