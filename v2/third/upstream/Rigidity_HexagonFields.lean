import Rigidity_HexagonMass
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction
noncomputable section

def index (k : Fin 3) (u : Bool):=if u then far k else origin k
theorem canonical_row : ∀ k u,rings (index k u)={prev k u,after k u,core k} ∧
  prev k u∉({after k u,core k}:Finset (Fin 9)) ∧ after k u≠core k := by decide +kernel
theorem clean_indices : ∀ k u,representative (index k u)=side k u ∧ index k u∉patterns (side k (!u)) ∧ index k u∈patterns (core k) := by decide +kernel

variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
theorem side_degree {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I)
    (reg : ∀ x,row (matrixOf E) w x=1/3) (k : Fin 3) (u : Bool) (x : Fibre φ (side k u)) :
    fibreField E φ w x.val (side k (!u))+fibreField E φ w x.val (core k)=push φ w (core k) := by
  let f:=fibreField E φ w x.val
  let p:=push φ w
  have cut : (∑ j∈choices k u,f j)=row (matrixOf E) w x.val := by
    rw [←fibre_ledger E φ w x.val]
    apply sum_subset (subset_univ _);intro j _ off;apply fibre_miss;intro y label edge
    have d:=m.edge _ _ edge;rw [x.property,label] at d;exact off ((side_options k u).2.2 _ d)
  have pay {j : Fin 9} (adj : completePair (side k u) j) : f j=p j := by
    apply fibre_full;intro y hy;apply m.complete;simpa only [x.property,hy] using adj
  have roots:=six_incidences m w reg (index k u)
  obtain ⟨eq,h₁,h₂⟩:=canonical_row k u
  rw [eq] at roots;unfold value at roots
  rw [sum_insert h₁,sum_insert (by simpa using h₂ : after k u∉({core k}:Finset (Fin 9))),sum_singleton] at roots
  obtain ⟨hp,ha,hm⟩:=choice_diff k u
  unfold choices at cut
  rw [sum_insert hp,sum_insert ha,sum_insert (by simpa using hm : side k (!u)∉({core k}:Finset (Fin 9))),
    sum_singleton,reg,pay (side_options k u).1,pay (side_options k u).2.1] at cut
  change f (side k (!u))+f (core k)=p (core k)
  change p (prev k u)+(p (after k u)+p (core k))=1/3 at roots
  linarith only [cut,roots]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.canonical_row
#print axioms SparseHalfSuite.Graphon.Hexagon.clean_indices
#print axioms SparseHalfSuite.Graphon.Hexagon.side_degree

