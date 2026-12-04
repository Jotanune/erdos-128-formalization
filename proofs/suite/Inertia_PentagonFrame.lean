import Inertia_ContactHost
import Model_Pentagon
open Finset R3Spectral
namespace SparseHalfSuite.PentagonFrame
open Schur FiniteCheck.Pentagon
noncomputable section

def singleton (r i : Fin 5) : Bool := i==r
def pair (r i : Fin 5) := adjacent r i

/-- All independent contacts on the five marked vertices. -/
theorem profiles : ∀ b : Fin 5→Bool,
    (∀ i j,b i=true → b j=true → adjacent i j=false) →
    (∀ i,b i=false) ∨ (∃ r,∀ i,b i=singleton r i) ∨ ∃ r,∀ i,b i=pair r i := by
  decide

theorem common_neighbor : ∀ i j : Fin 5, adjacent i j=false →
    ∃ k,pair i k=true ∧ pair j k=true := by decide

def pattern (a b : Fin 5→Bool) (join : Bool) (i j : Fin 7) : Bool :=
  if hi : i.val<5 then
    if hj : j.val<5 then adjacent ⟨i.val,hi⟩ ⟨j.val,hj⟩ else
    if j.val=5 then a ⟨i.val,hi⟩ else b ⟨i.val,hi⟩
  else if hj : j.val<5 then (if i.val=5 then a ⟨j.val,hj⟩ else b ⟨j.val,hj⟩)
  else i != j && join

def onBlock (e : Extension) (i j : e.vertices) := e.base.rows[i.val]!.testBit j.val

def placement (e : Extension) (r : Fin 5) (reverse : Bool) (i : e.vertices) : Fin 7 :=
  if i.val<5 then ⟨(r.val+(if reverse then 5-i.val else i.val))%5,by omega⟩
  else ⟨min i.val 6,by omega⟩

theorem pendant_copy : ∀ (r : Fin 5) (i j : Extension.pendant.vertices),
    pattern (singleton r) (singleton r) false (placement .pendant r false i) (placement .pendant r false j)=
    onBlock .pendant i j := by decide

theorem two_step_copy : ∀ (r : Fin 5) (i j : Extension.twoStep.vertices),
    pattern (pair r) (fun _=>false) true (placement .twoStep r false i) (placement .twoStep r false j)=
    onBlock .twoStep i j := by decide

theorem missing_copy : ∀ (r s : Fin 5),adjacent r s=true → ∃ flip : Bool,
    ∀ i j : Extension.missing.vertices,pattern (pair r) (pair s) false
      (placement .missing r flip i) (placement .missing r flip j)=onBlock .missing i j := by decide

end
end SparseHalfSuite.PentagonFrame
#print axioms SparseHalfSuite.PentagonFrame.profiles
#print axioms SparseHalfSuite.PentagonFrame.common_neighbor
#print axioms SparseHalfSuite.PentagonFrame.pendant_copy
#print axioms SparseHalfSuite.PentagonFrame.two_step_copy
#print axioms SparseHalfSuite.PentagonFrame.missing_copy
