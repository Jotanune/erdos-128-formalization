import Main_ColoredResidualSample
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section

def fourPairs (I : Type) : (Fin 4→I) ≃ (I×I)×(I×I) where
  toFun z:=((z 0,z 1),(z 2,z 3))
  invFun p:=![p.1.1,p.1.2,p.2.1,p.2.2]
  left_inv z:=by funext i;fin_cases i <;> rfl
  right_inv _:=rfl

theorem four_pair_average {I : Type} [Fintype I] (w : V I) (f : V ((I×I)×(I×I))) :
    average (sample w 4) (f ∘ fourPairs I)=average (productLaw (productLaw w w) (productLaw w w)) f := by
  let π:=productLaw (productLaw w w) (productLaw w w)
  have grouped (u : Fin 4→I) : sample w 4 u=π (fourPairs I u):=by simp [sample,Fin.prod_univ_succ,π,productLaw,fourPairs];ring
  change (∑ u,sample w 4 u*f (fourPairs I u))=∑ p,π p*f p
  simp_rw [grouped];exact (fourPairs I).sum_comp (fun p=>π p*f p)

def pricePolynomial {I : Type} (center : Bool) (base line e : V (I×I)) (R t H : V I) (T : ℝ) :=
  let bill:=fun p=>base p-T
  if center then independentProduct bill (independentProduct R H)+independentProduct line (independentProduct t H)+
    (fun p=>(163/500:ℝ)*independentProduct (independentProduct t t) (independentProduct t H) p)
  else independentProduct bill (independentProduct R R)+independentProduct line (independentProduct t R)+
    independentProduct e (independentProduct t t)

theorem price_polynomial_mean {I : Type} [Fintype I] (w : V I) (hw : capacities w) (center : Bool)
    (b l e : V (I×I)) (R t H : V I) (T : ℝ) :
    let π:=productLaw w w
    let m:=average w R
    let k:=average w t
    let h:=average w H
    average (sample w 4) ((pricePolynomial center b l e R t H T) ∘ fourPairs I)=
      if center then ((average π b-T)*m+k*average π l+163/500*k^3)*h
      else (average π b-T)*m^2+k*m*average π l+k^2*average π e := by
  intro π m k h
  have shift : average π (fun p=>b p-T)=average π b-T := by
    change average π (b-(fun _=>T))=_
    rw [map_sub,avg_constant π (product_probability hw hw)]
  rw [four_pair_average]
  cases center <;> simp only [pricePolynomial,Bool.false_eq_true,ite_true,ite_false,map_add,avg_scale,independent_mean,
    π,shift,m,h,k] <;> ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.four_pair_average
#print axioms SparseHalfSuite.ColoredCuts.price_polynomial_mean
