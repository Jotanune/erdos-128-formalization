import Rigidity_HexagonColour
import Rigidity_HexagonReduction
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction

def representative : Fin 6→Fin 9:=![0,1,2,3,4,5]
def first : Fin 3→Fin 9:=![0,1,2]
def last : Fin 3→Fin 9:=![3,4,5]
def core : Fin 3→Fin 9:=![6,7,8]
def origin : Fin 3→Fin 6:=![0,1,2]
def far : Fin 3→Fin 6:=![3,4,5]
def cycleStar (k : Fin 6):=univ.filter (fun j=>k∈patterns j)
def completePair (i j : Fin 9) : Prop:=Disjoint (patterns i) (patterns j) ∧ ∀ k,¬(Disjoint (patterns i) (patterns k) ∧ Disjoint (patterns j) (patterns k))
instance (i j) : Decidable (completePair i j) := by unfold completePair;infer_instance
def side (j : Fin 3) (upper : Bool):=if upper then last j else first j
def prev (j : Fin 3) (upper : Bool): Fin 9:=if upper then ![2,3,4] j else ![5,0,1] j
def after (j : Fin 3) (upper : Bool): Fin 9:=if upper then ![4,5,0] j else ![1,2,3] j
def choices (j : Fin 3) (u : Bool) : Finset (Fin 9):={prev j u,after j u,side j (!u),core j}
theorem canonical : Function.Injective patterns ∧ ∀ j,patterns (representative j)=near j := by decide +kernel
theorem distinct_patterns : ∀ i,¬Disjoint (patterns i) (patterns i) := by decide +kernel
theorem hub_indices : ∀ k,representative (origin k)=first k ∧ representative (far k)=last k ∧
  first k≠last k ∧ far k∉near (origin k) ∧ ∀ j,Disjoint (patterns (first k)) (patterns j) → Disjoint (patterns (last k)) (patterns j) → j=core k := by decide +kernel
theorem side_options : ∀ k u,completePair (side k u) (prev k u) ∧ completePair (side k u) (after k u) ∧
    ∀ j,Disjoint (patterns (side k u)) (patterns j) → j∈choices k u := by decide +kernel
theorem choice_diff : ∀ k u,prev k u∉({after k u,side k (!u),core k}:Finset (Fin 9)) ∧
  after k u∉({side k (!u),core k}:Finset (Fin 9)) ∧ side k (!u)≠core k := by decide +kernel
theorem core_separation : ∀ k i j,(i=first k ∨ i=last k) → Disjoint (patterns (core k)) (patterns j) → j≠first k → j≠last k → ¬Disjoint (patterns i) (patterns j) := by decide +kernel
theorem core_replacement : ∀ k i j,(i=core (k+1) ∨ i=core (k+2)) → Disjoint (patterns (core k)) (patterns j) →
  j≠core (k+1) → j≠core (k+2) → ¬Disjoint (patterns i) (patterns j) := by decide +kernel
theorem core_parts : ∀ k,core (k+1)≠core (k+2) ∧ ∀ j,Disjoint (patterns (core k)) (patterns j) →
  j∈({first k,last k,core (k+1),core (k+2)} : Finset (Fin 9)) := by decide +kernel
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.canonical
#print axioms SparseHalfSuite.Graphon.Hexagon.distinct_patterns
#print axioms SparseHalfSuite.Graphon.Hexagon.hub_indices
#print axioms SparseHalfSuite.Graphon.Hexagon.side_options
#print axioms SparseHalfSuite.Graphon.Hexagon.choice_diff
#print axioms SparseHalfSuite.Graphon.Hexagon.core_separation
#print axioms SparseHalfSuite.Graphon.Hexagon.core_replacement
#print axioms SparseHalfSuite.Graphon.Hexagon.core_parts

