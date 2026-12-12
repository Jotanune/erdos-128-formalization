import Model_Petersen
import Model_Pentagon
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.ParityModel
noncomputable section

/-- Four trace cells of a fixed parity, followed by two sides for each of three bits.
Switching parity complements every bit. -/
def word (odd : Bool) (cell : Fin 10) : ℕ :=
  (if odd then 7 else 0) ^^^ [0,3,5,6][cell.val]!
def incidence (odd : Bool) (cell side : Fin 10) : Bool :=
  (word odd cell).testBit ((side.val-4)/2) == ((side.val-4)%2==1)
def model (odd : Bool) (i j : Fin 10) : Bool :=
  if i.val<4 then (if j.val<4 then false else incidence odd i j)
  else if j.val<4 then incidence odd j i
  else i != j && ((i.val-4)/2==(j.val-4)/2)

def label (odd : Bool) (i : Fin 10) : Fin 10 :=
  if odd then ([0,1,2,3,6,7,5,8,4,9] : List (Fin 10))[i.val]!
  else ([0,1,2,3,7,6,8,5,9,4] : List (Fin 10))[i.val]!

theorem petersen_iso : ∀ p : Bool,Function.Bijective (label p) ∧
    ∀ i j,model p i j=FiniteCheck.Petersen.adjacent (label p i) (label p j) := by
  change ∀ p : Bool,( (∀ i j : Fin 10,label p i=label p j → i=j) ∧
    (∀ j : Fin 10,∃ i : Fin 10,label p i=j)) ∧ _
  decide

theorem push_half {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (φ : I→J)
    {w f : V I} (half : f∈halves w) : push φ f∈halves (push φ w) := by
  classical
  refine ⟨fun j=>⟨?_,?_⟩,(push_mass φ f).trans half.2⟩
  · apply sum_nonneg;intro i _;split <;> first | exact (half.1 i).1 | exact le_rfl
  · apply sum_le_sum;intro i _;by_cases e : φ i=j <;> simp [e,(half.1 i).2]

theorem complete_pullback {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (φ : I→J) (A : M J) {w : V I} (capacity : capacities w) :
    beta (fun i j=>A (φ i) (φ j)) w=beta A (push φ w) := by
  refine le_antisymm (hom_bound φ (fun _ _=>le_rfl) capacity) ?_
  obtain ⟨f,hf,eq,_⟩ := optimum (fun i j=>A (φ i) (φ j)) capacity
  have lower := beta_le (A:=A) (push_capacity φ capacity) (push_half φ hf)
  rwa [push_energy,eq] at lower

theorem petersen_reciprocal {I : Type} [Fintype I] (φ : I→Fin 10) {w : V I}
    (cap : capacities w) (balanced : push φ w=Regular.uniform (Fin 10)) :
    beta (fun i j=>FiniteCheck.realMatrix FiniteCheck.Petersen.adjacent (φ i) (φ j)) w=1/50 := by
  rw [complete_pullback φ _ cap,balanced,FiniteCheck.Petersen.exact_half]

theorem pentagon_reciprocal {I : Type} [Fintype I] (φ : I→Fin 5) {w : V I}
    (cap : capacities w) (balanced : push φ w=Regular.uniform (Fin 5)) :
    beta (fun i j=>FiniteCheck.realMatrix FiniteCheck.Pentagon.adjacent (φ i) (φ j)) w=1/50 := by
  rw [complete_pullback φ _ cap,balanced,FiniteCheck.Pentagon.exact_half]

end
end SparseHalfSuite.ParityModel
#print axioms SparseHalfSuite.ParityModel.petersen_iso
#print axioms SparseHalfSuite.ParityModel.push_half
#print axioms SparseHalfSuite.ParityModel.complete_pullback
#print axioms SparseHalfSuite.ParityModel.petersen_reciprocal
#print axioms SparseHalfSuite.ParityModel.pentagon_reciprocal
