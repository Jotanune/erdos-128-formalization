import Rigidity_SecondMass
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem exclusive_independent {E : I→I→Prop} [DecidableRel E] {t : Fin 12→I} {φ : I→Fin 25}
    (m : PatternMap E t φ) (w : V I) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (a b : Fin 25) (k : Fin 12)
    (check : swapValid a b k) (U : Finset I) (ind : Independent E U)
    (side : ∀ x∈U,φ x=a ∨ φ x=b) : value w U≤push φ w a := by
  obtain ⟨hit,absent,valid⟩:=check
  let S:=(star k).erase a
  let C:=univ.filter (fun x=>φ x∈S)
  have hc {x : I} (hx : x∈C) : φ x∈S := (mem_filter.mp hx).2
  have dis : Disjoint U C := by
    apply Finset.disjoint_left.mpr
    intro x h hx
    rcases side x h with eq|eq
    · exact (mem_erase.mp (hc hx)).1 eq
    · exact absent (eq ▸ mem_of_mem_erase (hc hx))
  have cross {x y : I} (hx : x∈C) (hy : y∈U) : ¬Disjoint (pattern (φ x)) (pattern (φ y)) := by
    rcases side y hy with eq|eq
    · rw [eq];intro sep
      exact Finset.disjoint_left.mp sep (mem_filter.mp (mem_of_mem_erase (hc hx))).2 (mem_filter.mp hit).2
    · rw [eq];exact valid _ (mem_insert_of_mem (hc hx)) _ (mem_insert_self _ _)
  have clean : Independent E (U∪C) := by
    intro x hx y hy edge
    rcases mem_union.mp hx with ux|cx <;> rcases mem_union.mp hy with uy|cy
    · exact ind x ux y uy edge
    · exact cross cy ux (m.edge x y edge).symm
    · exact cross cx uy (m.edge x y edge)
    · apply Finset.disjoint_left.mp (m.edge x y edge)
      · exact (mem_filter.mp (mem_of_mem_erase (hc cx))).2
      · exact (mem_filter.mp (mem_of_mem_erase (hc cy))).2
  have both:=high _ clean
  change (∑ x∈U∪C,w x)≤1/3 at both
  rw [sum_union dis] at both
  have starEq:=(constraints m w reg high).1 k
  have rem:=sum_erase_add (s:=star k) (push φ w) hit
  have bill:=class_bill φ w S
  change (∑ j∈S,push φ w j)=∑ j∈C,w j at bill
  change (∑ j∈S,push φ w j)+push φ w a=∑ j∈star k,push φ w j at rem
  change (∑ j∈star k,push φ w j)=1/3 at starEq
  unfold value;linarith only [both,bill,rem,starEq]
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.exclusive_independent

