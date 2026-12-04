import Main_ColoredCoverWitness
namespace SparseHalfSuite.ColoredCuts.MaskCode

/-- A list of nonoverlapping consecutive interval lengths can be checked in
bounded modules without assuming that any untested tail is empty. -/
def coverBlocks (F:Nat→Nat→Prop) (s:Nat):List Nat→Prop
  | []=>True
  | n::rest=>F s n ∧ coverBlocks F (s+n) rest

theorem block_at (F:Nat→Nat→Prop) (s:Nat) (ns:List Nat) (all:coverBlocks F s ns) (i:Nat)
    (lo:s≤ i) (hi:i<s+ns.sum):
    ∃ start count,start≤ i ∧ i<start+count ∧ F start count:=by
  induction ns generalizing s with
  | nil=>simp at hi;omega
  | cons n rest ih=>
    by_cases first:i<s+n
    · exact ⟨s,n,lo,first,all.1⟩
    · have bound:i<s+n+rest.sum:=by simpa [Nat.add_assoc] using hi
      exact ih (s+n) all.2 (by omega) bound

theorem block_parsed {α:Type} {limit low count:Nat} (m:Array α) (src:Option (Array α))
    (ok:src=some m) (P:(k:Nat)→k<limit→α→Bool)
    (all:(match src with
      | none=>false
      | some a=>bounded count (fun j=>if h:low+j<limit then (a[low+j]?.map (P _ h)).getD false else false))=true)
    (j:Nat) (bound:j<count):
    ∃ (h:low+j<limit) (v:α),m[low+j]?=some v ∧ P (low+j) h v=true:=by
  subst src
  have good:=((bounded_iff _ _).mp all) j bound
  by_cases h:low+j<limit
  · have eq:((m[low+j]?).map (P _ h)).getD false=true:=by simpa only [h,dif_pos] using good
    cases t:m[low+j]? with
    | none=>simp [t] at eq
    | some v=>exact ⟨h,v,rfl,by simpa only [t,Option.map_some,Option.getD_some] using eq⟩
  · simp [h] at good
end SparseHalfSuite.ColoredCuts.MaskCode
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.block_at
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.block_parsed
