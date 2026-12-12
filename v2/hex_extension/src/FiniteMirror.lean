import ThirdCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Finite
open Minimum PathStructure DegreeReduction Hexagon Vega Crown
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {n : ℕ}

/-- The deletion 2i−1 in the usual Vega numbering, where i=n+2. -/
def farBlue (n : ℕ) : Site n:=.inl (blue (Fin.last (n+1)))

def swap : Fin 3 → Fin 3:=![1,0,2]

theorem swap_twice : ∀ i,swap (swap i)=i:=by decide +kernel
theorem swap_eq (i j : Fin 3) : swap i=swap j ↔ i=j:=by
  constructor
  · intro h
    simpa only [swap_twice] using congrArg swap h
  · exact congrArg swap

def reverseCore : Core n→Core n
  | .inl i=>blue i.rev
  | .inr (.inl i)=>red i.rev
  | .inr (.inr i)=>green i.rev

theorem zone_reverse (i : Core n) : zone (reverseCore i)=swap (zone i):=by
  rcases i with _|_|_ <;> rfl

theorem base_reverse (i j : Core n) : base n (reverseCore i) (reverseCore j)=base n i j:=by
  rcases i with _|_|_ <;> rcases j with _|_|_ <;>
    simp only [base,andMatrix,cyclic,reverseCore,red,green,blue,position,Fin.val_rev,
      decide_eq_true_eq] <;> (split <;> split <;> first | rfl | omega)

def mirror : Site n→Site n
  | .inl i=>.inl (reverseCore i)
  | .inr (.inl i)=>.inr (.inl (swap i))
  | .inr (.inr (.inl i))=>.inr (.inr (.inl (swap i)))
  | .inr (.inr (.inr i))=>.inr (.inr (.inr i))

theorem mirror_twice (i : Site n) : mirror (mirror i)=i:=by
  rcases i with (i|i|i)|i|i|i <;>
    simp only [mirror,reverseCore,red,blue,green,Fin.rev_rev,swap_twice]

theorem mirror_graph (i j : Site n) : graph n (mirror i) (mirror j)=graph n i j:=by
  rcases i with i|i|i|i <;> rcases j with j|j|j|j <;>
    simp only [graph,matrix,mirror,base_reverse,zone_reverse,swap_eq]

theorem mirror_root (n : ℕ) : mirror (root n)=farBlue n:=by
  simp [root,farBlue,red,mirror,reverseCore]

theorem mirror_centre (n : ℕ) : mirror (Y n)=Y n:=rfl

end
end SparseHalfSuite.Graphon.Third.Finite
#print axioms SparseHalfSuite.Graphon.Third.Finite.swap_twice
#print axioms SparseHalfSuite.Graphon.Third.Finite.swap_eq
#print axioms SparseHalfSuite.Graphon.Third.Finite.zone_reverse
#print axioms SparseHalfSuite.Graphon.Third.Finite.base_reverse
#print axioms SparseHalfSuite.Graphon.Third.Finite.mirror_twice
#print axioms SparseHalfSuite.Graphon.Third.Finite.mirror_graph
#print axioms SparseHalfSuite.Graphon.Third.Finite.mirror_root
#print axioms SparseHalfSuite.Graphon.Third.Finite.mirror_centre
