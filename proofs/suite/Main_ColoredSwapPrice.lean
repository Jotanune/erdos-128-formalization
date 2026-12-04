import Main_ColoredRootFields
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

theorem two_root_integral {I : Type} [Fintype I] (w : V I) (law : capacities w) (f : I→I→I×I→ℝ) :
    average (sample w 6) (fun u=>f (u 0) (u 3) (u 1,u 2))=
    average (productLaw w w) (fun p=>average (productLaw w w) (f p.1 p.2)) := by
  let G (q : PairTriple I):=f q.1.1 q.1.2 q.2.1
  let F:=G ∘ sixPairs I
  let s:=(Equiv.swap (2:Fin 6) 3).trans (Equiv.swap 1 3)
  have he (u : Fin 6→I) : F (u ∘ s)=f (u 0) (u 3) (u 1,u 2) := rfl
  change (∑ u,sample w 6 u*_)=_
  simp_rw [←he]
  change average (sample w 6) (fun u=>F (u ∘ s))=_
  rw [expectation_permutation w s F]
  change average (sample w 6) (G ∘ sixPairs I)=_
  rw [six_pair_average,product_average]
  let π := productLaw w w
  congr 1;funext p
  rw [product_average]
  change average π (fun k=>average π (fun _=>f p.1 p.2 k))=_
  simp_rw [avg_constant π (product_probability law law)]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]
def swapColour (eRoot otherEdge col : Bool) : Bool := if col then !eRoot else otherEdge
def swappedShore (E : I→I→Prop) [DecidableRel E] (S : Finset I) (u v : I) : Finset I :=
  univ.filter (fun j=>swapColour (decide (E u j)) (decide (E v j)) (decide (j∈S)))
def insideFlag (A : M I) (S : Finset I) (p : I×I) : ℝ :=
  if decide (p.1∈S)=decide (p.2∈S) then A p.1 p.2/2 else 0

theorem inside_flag_price (A : M I) (w : V I) (hw : capacities w) (S : Finset I) :
    average (productLaw w w) (insideFlag A S)=insideCost A w S := by
  obtain ⟨_,price,_,_,_⟩:=pair_observables A w hw S
  have eq : insideFlag A S=(fun p=>(pairSame A S S p+pairSame A Sᶜ Sᶜ p)/2):=by
    funext p;by_cases i : p.1∈S <;> by_cases j : p.2∈S <;> simp [insideFlag,pairSame,i,j]
  rw [eq];exact price

def swapRow (side other edge : Bool) (a : ColourSix) : ℝ :=
  let sh k:=swapColour (a.2 0 k) (a.2 3 k) (a.1 k)
  rootAnchor side other edge a*
    ((if sh 1=sh 2 then bit (a.2 1 2)/2 else 0)-
     (if a.1 1=a.1 2 then bit (a.2 1 2)/2 else 0))

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.two_root_integral
#print axioms SparseHalfSuite.ColoredCuts.inside_flag_price
