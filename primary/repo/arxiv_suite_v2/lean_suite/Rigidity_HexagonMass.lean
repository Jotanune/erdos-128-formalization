import Rigidity_HexagonMap
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction
noncomputable section

def rings : Fin 6→Finset (Fin 9):=![{1,5,6},{0,2,7},{1,3,8},{2,4,6},{3,5,7},{0,4,8}]
def evens : Finset (Fin 9):={0,2,4}
def odds : Finset (Fin 9):={1,3,5}
theorem rings_exact : ∀ i,cycleStar i=rings i := by decide +kernel
theorem parities : ∀ i j,(i∈evens ∧ j∈evens) ∨ (i∈odds ∧ j∈odds) → ¬Disjoint (patterns i) (patterns j) := by decide +kernel

theorem integral_classes {I : Type} [Fintype I] (φ : I→Fin 9) (w : V I) (S : Finset (Fin 9)) :
    value (push φ w) S=value w (univ.filter (fun x=>φ x∈S)) := by
  have eq:=push_test φ w (fun k=>if k∈S then 1 else 0)
  simpa [value,mul_ite,sum_filter] using eq

theorem six_incidences {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
    {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (k : Fin 6) : value (push φ w) (rings k)=1/3 := by
  rw [←rings_exact,integral_classes,←reg (t k)]
  unfold value row matrixOf;rw [sum_filter]
  apply sum_congr rfl;intro x _
  by_cases h : E (t k) x
  · simp [cycleStar,(m.trace k x).mpr h,h]
  · have off : k∉patterns (φ x):=fun mem=>h ((m.trace k x).mp mem)
    simp [cycleStar,off,h]

def totalCore (p : V (Fin 9)):=p 6+p 7+p 8
def shift (p : V (Fin 9)):=1/6-totalCore p/2

theorem hexagon_masses {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
    {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I) (law : capacities w)
    (reg : ∀ x,row (matrixOf E) w x=1/3) (high : ∀ U : Finset I,Independent E U → value w U≤1/3) :
    let p:=push φ w
    (∀ k,p (first k)=p (core k)+shift p ∧ p (last k)=p (core k)+shift p) ∧ 1/3≤totalCore p := by
  intro p
  have eq:=six_incidences m w reg
  have e0:=eq 0;have e1:=eq 1;have e2:=eq 2;have e3:=eq 3;have e4:=eq 4;have e5:=eq 5
  change value p {1,5,6}=1/3 at e0;change value p {0,2,7}=1/3 at e1
  change value p {1,3,8}=1/3 at e2;change value p {2,4,6}=1/3 at e3
  change value p {3,5,7}=1/3 at e4;change value p {0,4,8}=1/3 at e5
  have bound : value p evens≤1/3 := by
    rw [show p=push φ w from rfl,integral_classes];apply high
    intro x hx y hy edge;exact parities _ _ (Or.inl ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩) (m.edge x y edge)
  have total : ∑ j,p j=1:=(push_capacity φ law).2
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at total
  change p 0+(p 1+(p 2+(p 3+(p 4+(p 5+(p 6+(p 7+(p 8+0))))))))=1 at total
  simp (disch := decide) only [evens,value,sum_insert,sum_singleton] at e0 e1 e2 e3 e4 e5 bound
  constructor
  · intro k;fin_cases k
    · change p 0=_ ∧ p 3=_;change p 0=p 6+shift p ∧ p 3=p 6+shift p;unfold shift totalCore;constructor <;> linarith
    · change p 1=p 7+shift p ∧ p 4=p 7+shift p;unfold shift totalCore;constructor <;> linarith
    · change p 2=p 8+shift p ∧ p 5=p 8+shift p;unfold shift totalCore;constructor <;> linarith
  · unfold totalCore;linarith
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.rings_exact
#print axioms SparseHalfSuite.Graphon.Hexagon.parities
#print axioms SparseHalfSuite.Graphon.Hexagon.integral_classes
#print axioms SparseHalfSuite.Graphon.Hexagon.six_incidences
#print axioms SparseHalfSuite.Graphon.Hexagon.hexagon_masses

