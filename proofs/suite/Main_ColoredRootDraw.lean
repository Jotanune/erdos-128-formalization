import Main_ColoredSixLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section

/-- Coordinates zero and three label the ordered roots. The remaining
two factors use independent neighbours of the first root. -/
theorem root_pair_integration {I : Type} [Fintype I] (w : V I) (law : capacities w) (a b d : I→I→ℝ) :
    average (sample w 6) (fun u=>a (u 0) (u 3)*b (u 0) (u 1)*d (u 0) (u 2))=
    average w (fun v=>average w (a v)*average w (b v)*average w (d v)) := by
  let G (q : PairTriple I):=a q.1.1 q.1.2*b q.1.1 q.2.1.2*d q.1.1 q.2.1.1
  let F:=G ∘ sixPairs I
  let s:=Equiv.swap (1 : Fin 6) 3
  have obs (u : Fin 6→I) : F (u ∘ s)=a (u 0) (u 3)*b (u 0) (u 1)*d (u 0) (u 2) := rfl
  change (∑ u,sample w 6 u*_)=_
  simp_rw [←obs]
  change average (sample w 6) (fun u=>F (u ∘ s))=_
  rw [expectation_permutation w s F]
  change average (sample w 6) (G ∘ sixPairs I)=_
  rw [six_pair_average,product_average]
  let π := productLaw w w
  have inner (p : I×I) : average (productLaw π π) (fun q=>G (p,q))=
      a p.1 p.2*average w (b p.1)*average w (d p.1) := by
    rw [product_average]
    change average π (fun k=>average π (fun _=>a p.1 p.2*b p.1 k.2*d p.1 k.1))=_
    simp_rw [avg_constant π (product_probability law law)]
    rw [product_average]
    change average w (fun j=>average w (fun i=>a p.1 p.2*b p.1 i*d p.1 j))=_
    have reorder (j : I) : (fun i=>a p.1 p.2*b p.1 i*d p.1 j)=(fun i=>(a p.1 p.2*d p.1 j)*b p.1 i):=by funext i;ring
    simp_rw [reorder,avg_scale]
    rw [show (fun j=>a p.1 p.2*d p.1 j*average w (b p.1))=(fun j=>(a p.1 p.2*average w (b p.1))*d p.1 j) by funext j;ring,avg_scale]
  change average π (fun p=>average (productLaw π π) (fun q=>G (p,q)))=_
  simp_rw [inner]
  rw [product_average]
  congr 1;funext v
  change average w (fun c=>a v c*average w (b v)*average w (d v))=_
  rw [show (fun c=>a v c*average w (b v)*average w (d v))=(fun c=>(average w (b v)*average w (d v))*a v c) by funext c;ring,avg_scale];ring

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.root_pair_integration
