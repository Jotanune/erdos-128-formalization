import Main_ColoredPairs
import Main_ColoredPermutations
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section

abbrev PairTriple (I : Type):=(I×I)×(I×I)×(I×I)
def sixPairs (I : Type) : (Fin 6→I) ≃ PairTriple I where
  toFun u:=((u 0,u 1),(u 2,u 3),(u 4,u 5))
  invFun a:=![a.1.1,a.1.2,a.2.1.1,a.2.1.2,a.2.2.1,a.2.2.2]
  left_inv u:=by funext i;fin_cases i <;> rfl
  right_inv a:=rfl

theorem six_pair_average {I : Type} [Fintype I] (w : V I) (f : V (PairTriple I)) :
    average (sample w 6) (f ∘ sixPairs I)=
      average (productLaw (productLaw w w) (productLaw (productLaw w w) (productLaw w w))) f := by
  let π:=productLaw w w
  let prob:=productLaw π (productLaw π π)
  have grouped (u : Fin 6→I) : sample w 6 u=prob (sixPairs I u):=by
    simp [sample,Fin.prod_univ_succ,prob,π,productLaw,sixPairs];ring
  change (∑ u,sample w 6 u*f (sixPairs I u))=∑ a,prob a*f a
  simp_rw [grouped];exact (sixPairs I).sum_comp (fun a=>prob a*f a)

theorem triple_factor {I : Type} [Fintype I] (w : V I) (a b k : V (I×I)) :
    average (sample w 6) (fun u=>a (u 0,u 1)*b (u 2,u 3)*k (u 4,u 5))=
      average (productLaw w w) a*average (productLaw w w) b*average (productLaw w w) k := by
  let π:=productLaw w w
  let f (z : PairTriple I):=a z.1*b z.2.1*k z.2.2
  change average (sample w 6) (f ∘ sixPairs I)=_
  rw [six_pair_average,product_average]
  have inner (x : I×I) : average (productLaw π π) (fun z=>f (x,z))=a x*(average π b*average π k):=by
    rw [product_average]
    have part (y : I×I) : average π (fun z=>f (x,y,z))=a x*b y*average π k:=avg_scale π k (a x*b y)
    simp_rw [part]
    rw [show (fun y=>a x*b y*average π k)=(fun y=>(a x*average π k)*b y) by funext y;ring,avg_scale];ring
  change average π (fun x=>average (productLaw π π) (fun z=>f (x,z)))=_
  simp_rw [inner]
  rw [show (fun x=>a x*(average π b*average π k))=(fun x=>(average π b*average π k)*a x) by funext x;ring,avg_scale];ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.six_pair_average
#print axioms SparseHalfSuite.ColoredCuts.triple_factor
