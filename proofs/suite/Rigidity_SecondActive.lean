import Rigidity_SecondIndependent
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem empty_unjoined_pair {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E)
    {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (i : Fin 8)
    (miss : ∀ x y,φ x=left i → φ y=right i → ¬E x y) :
    ∀ x,φ x≠left i ∧ φ x≠right i := by
  let a:=left i
  let b:=right i
  let S : Finset (Fin 25):={a,b}
  let U:=univ.filter (fun x=>φ x∈S)
  have shape {x : I} (hx : x∈U) : φ x=a ∨ φ x=b := by simpa [S] using (mem_filter.mp hx).2
  have safe : Independent E U := by
    intro x hx y hy edge
    rcases shape hx with xh|xh <;> rcases shape hy with yh|yh
    · have h:=m.edge x y edge;rw [xh,yh] at h;exact distinct_sites _ h
    · exact miss x y xh yh edge
    · exact miss y x yh xh (sy edge)
    · have h:=m.edge x y edge;rw [xh,yh] at h;exact distinct_sites _ h
  have cap:=exclusive_independent m w reg high a b _ (exchanges i).1 U safe (fun _ hx=>shape hx)
  have eq:=equal_exclusive_shores m w reg high i
  have diff : a≠b := by
    intro same
    have old : a∈star (leftIndex i):=(exchanges i).1.1
    rw [same] at old
    exact (exchanges i).1.2.1 old
  have sum : value w U=push φ w a+push φ w b := by
    change value w (univ.filter (fun x=>φ x∈S))=_
    rw [←class_bill];simp [value,S,diff]
  have zero : value w U≤0 := by change push φ w a=push φ w b at eq;linarith
  have empty (x : I) : x∉U := by
    intro hit;have large : w x≤value w U:=single_le_sum (f:=w) (fun j _=>law.1 j) hit
    linarith only [zero,large,positive x]
  intro x;constructor
  · intro hx;exact empty x (mem_filter.mpr ⟨mem_univ _,by simp [S,hx,a]⟩)
  · intro hx;exact empty x (mem_filter.mpr ⟨mem_univ _,by simp [S,hx,b]⟩)

end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.empty_unjoined_pair

