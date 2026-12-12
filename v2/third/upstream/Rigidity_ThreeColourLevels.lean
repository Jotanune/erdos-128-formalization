import Rigidity_ThreeColourPaths
open Finset
namespace SparseHalfSuite.Graphon.ColourWalk
noncomputable section
variable {X : Type}
theorem cyclic_or_equal : ∀ i j : Fin 3,i=j ∨ j=i+1 ∨ i=j+1 := by decide +kernel

theorem ordered_edge {A : X→X→Prop} (short : ∀ v,¬arrives A 6 v) (col : X→Fin 3)
    (direction : ∀ x y,A x y → col y=col x+1)
    (compare : ∀ x y,col y=col x+1 → A x y ∨ ∃ z,A y z ∧ A z x) :
    ∀ x y,A x y ↔ col y=col x+1 ∧ level A x<level A y := by
  intro x y;constructor
  · intro e;exact ⟨direction x y e,level_arc short e⟩
  · rintro ⟨next,lt⟩;rcases compare x y next with yes|⟨z,e,f⟩
    · exact yes
    · exact False.elim (lt.asymm (lt_trans (level_arc short e) (level_arc short f)))

theorem monochrome_level {A : X→X→Prop} (short : ∀ v,¬arrives A 6 v) (col : X→Fin 3)
    (compare : ∀ x y,col y=col x+1 → A x y ∨ ∃ z,A y z ∧ A z x)
    {x y : X} (eq : level A x=level A y) : col x=col y := by
  have differ (u v : X) (next : col v=col u+1) : level A u≠level A v := by
    rcases compare u v next with e|⟨z,e,f⟩
    · exact (level_arc short e).ne
    · exact (lt_trans (level_arc short e) (level_arc short f)).ne'
  rcases cyclic_or_equal (col x) (col y) with same|s|s
  · exact same
  · exact False.elim (differ _ _ s eq)
  · exact False.elim (differ _ _ s eq.symm)

theorem earlier_level {A : X→X→Prop} (short : ∀ v,¬arrives A 6 v) (y : X) {n : ℕ}
    (l : n≤level A y) : ∃ x,level A x=n := by
  generalize eq : level A y=m at l
  induction m generalizing y with
  | zero=>exact ⟨y,by omega⟩
  | succ m ih=>
    by_cases h : n=m+1
    · exact ⟨y,by omega⟩
    · obtain ⟨x,prev,_⟩:=previous short y _ eq
      exact ih x prev (by omega)

theorem level_colour {A : X→X→Prop} (short : ∀ v,¬arrives A 6 v) (col : X→Fin 3)
    (direction : ∀ x y,A x y → col y=col x+1)
    (compare : ∀ x y,col y=col x+1 → A x y ∨ ∃ z,A y z ∧ A z x)
    (u : X) (base : level A u=0) (x : X) : col x=col u+step (level A x) := by
  generalize eq : level A x=n
  induction n generalizing x with
  | zero=>simpa [step] using monochrome_level short col compare (eq.trans base.symm)
  | succ n ih=>
    obtain ⟨y,h,e⟩:=previous short x _ eq
    rw [direction _ _ e,ih y h];rw [step,add_assoc]
end
end SparseHalfSuite.Graphon.ColourWalk
#print axioms SparseHalfSuite.Graphon.ColourWalk.cyclic_or_equal
#print axioms SparseHalfSuite.Graphon.ColourWalk.ordered_edge
#print axioms SparseHalfSuite.Graphon.ColourWalk.monochrome_level
#print axioms SparseHalfSuite.Graphon.ColourWalk.earlier_level
#print axioms SparseHalfSuite.Graphon.ColourWalk.level_colour

