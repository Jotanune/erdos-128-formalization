import Rigidity_PatternPartition
open Finset
namespace SparseHalfSuite.Graphon
namespace CoverBudget
variable {J : Type} [LinearOrder J]

def trim (S : Finset J) : Finset J := if h : S.Nonempty then S.erase (S.min' h) else ∅
def enlarge (C S : Finset J) : Finset J :=
  if h : (C \ S).Nonempty then insert ((C \ S).min' h) S else S

theorem trim_subset (S : Finset J) : trim S⊆S := by
  unfold trim;split
  · exact erase_subset _ _
  · exact empty_subset _

theorem enlarge_subset {C S : Finset J} (sub : S⊆C) : enlarge C S⊆C := by
  unfold enlarge;split
  · rename_i h;exact insert_subset (mem_sdiff.mp ((C \ S).min'_mem h)).1 sub
  · exact sub

theorem trim_enlarge {S T C : Finset J} (tc : T⊆C) (dis : Disjoint S T) :
    Disjoint (enlarge C S) (trim T) := by
  apply Finset.disjoint_left.mpr
  intro j hj tj
  have t := trim_subset T tj
  have out := fun (s : j∈S)=>Finset.disjoint_left.mp dis s t
  unfold enlarge at hj
  split at hj
  · rename_i h
    rcases mem_insert.mp hj with key|key
    · have small : T⊆C \ S := fun k hk=>mem_sdiff.mpr ⟨tc hk,fun ins=>Finset.disjoint_left.mp dis ins hk⟩
      have ne : T.Nonempty := ⟨j,t⟩
      have same : j=T.min' ne := le_antisymm (key ▸ (C \ S).min'_le _ (small (T.min'_mem ne))) (T.min'_le _ t)
      simp [trim,ne,same] at tj
    · exact out key
  · exact out hj

/-- Two distinguished elements are removed from the palette. Disjoint input
sets retain disjoint images even when one set must borrow a missing colour. -/
def palette (a b : J) (C X : Finset J) : Finset J :=
  if a∈X ∧ b∈X then enlarge C (X∩C)
  else if a∈X ∨ b∈X then X∩C else trim (X∩C)

theorem palette_subset (a b : J) (C X : Finset J) : palette a b C X⊆C := by
  unfold palette;split
  · exact enlarge_subset (inter_subset_right)
  · split
    · exact inter_subset_right
    · exact (trim_subset _).trans inter_subset_right

theorem palette_disjoint (a b : J) (C : Finset J) {X Y : Finset J} (dis : Disjoint X Y) :
    Disjoint (palette a b C X) (palette a b C Y) := by
  have both : Disjoint (X∩C) (Y∩C) := dis.mono inter_subset_left inter_subset_left
  by_cases hx : a∈X ∧ b∈X
  · have ay : a∉Y := fun hy=>Finset.disjoint_left.mp dis hx.1 hy
    have by' : b∉Y := fun hy=>Finset.disjoint_left.mp dis hx.2 hy
    simpa [palette,hx,ay,by'] using trim_enlarge (C:=C) inter_subset_right both
  by_cases hy : a∈Y ∧ b∈Y
  · have ax : a∉X := fun h=>Finset.disjoint_left.mp dis h hy.1
    have bx : b∉X := fun h=>Finset.disjoint_left.mp dis h hy.2
    simpa [palette,hy,ax,bx] using (trim_enlarge (C:=C) inter_subset_right both.symm).symm
  have sub (S : Finset J) (h : ¬(a∈S ∧ b∈S)) : palette a b C S⊆S∩C := by
    unfold palette;rw [if_neg h];split
    · exact Subset.rfl
    · exact trim_subset _
  exact both.mono (sub X hx) (sub Y hy)
end CoverBudget
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.CoverBudget.trim_subset
#print axioms SparseHalfSuite.Graphon.CoverBudget.enlarge_subset
#print axioms SparseHalfSuite.Graphon.CoverBudget.trim_enlarge
#print axioms SparseHalfSuite.Graphon.CoverBudget.palette_disjoint
#print axioms SparseHalfSuite.Graphon.CoverBudget.palette_subset
