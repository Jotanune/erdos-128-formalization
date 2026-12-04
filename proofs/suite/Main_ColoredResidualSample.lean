import Main_ColoredCubicSampling
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def independentProduct {J L : Type} (f : V J) (g : V L) (p : J×L):=f p.1*g p.2
def leading {J : Type} (f : V J) (p : J×J):=f p.1
theorem leading_mean (w : V I) (hw : capacities w) (g : V I) :
    average (productLaw w w) (leading g)=average w g := by
  rw [product_average];simp only [leading,avg_constant w hw]
theorem independent_mean {J L : Type} [Fintype J] [Fintype L] (w : V J) (v : V L) (f : V J) (g : V L) :
    average (productLaw w v) (independentProduct f g)=average w f*average v g:=product_separable w v f g

def anchorPolynomial {J : Type} (center other : Bool) (inner cross yy rr : V (J×J)) (R K : V J) (T : ℝ) :
    V ((J×J)×(J×J)) :=
  let first:=fun p=>inner p/2-T
  let size:=if center then leading R else independentProduct R R
  let left:=if center then leading K else independentProduct K R
  let right:=if other then fun p=>-(yy p+rr p)/4 else fun p=>cross p/2
  let curvature:=if center then fun p=>(163/4000:ℝ)*leading K p else fun p=>rr p/8
  independentProduct first size+independentProduct left right+independentProduct (independentProduct K K) curvature

theorem anchor_polynomial_mean (w : V I) (hw : capacities w) (center other : Bool)
    (inner cross yy rr : V (I×I)) (R K : V I) (T : ℝ) :
    let π:=productLaw w w
    let m:=average w R
    let t:=average w K/2
    let e:=average π rr/2
    let j:=average π yy/2
    let c:=average π cross
    let b:=average π inner/2
    average (productLaw π π) (anchorPolynomial center other inner cross yy rr R K T)=
      (if center then (b-T)*m else (b-T)*m^2)+
      (if center then t else t*m)*(if other then -(j+e) else c)+
      (if center then (163/500)*t^3 else t^2*e) := by
  intro π m t e j c b
  have div (g : V (I×I)) (s : ℝ) : average π (fun p=>g p/s)=average π g/s:=by
    rw [show (fun p=>g p/s)=(fun p=>s⁻¹*g p) by funext p;ring,avg_scale];ring
  have head : average π (fun p=>inner p/2-T)=average π inner/2-T := by
    change average π ((fun p=>inner p/2)-(fun _=>T))=_
    rw [map_sub,div,avg_constant π (product_probability hw hw)]
  have neg : average π (fun p=>-(yy p+rr p)/4)=-(average π yy+average π rr)/4 := by
    have eq : (fun p=>-(yy p+rr p)/4)=(fun p=>(-(yy+rr)) p/4):=rfl
    rw [eq,div,map_neg,map_add]
  cases center <;> cases other <;>
    simp only [anchorPolynomial,Bool.false_eq_true,ite_true,ite_false,map_add,independent_mean,leading_mean w hw,
      head,neg,div,avg_scale,m,t,b,e,c,j,π] <;> ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.leading_mean
#print axioms SparseHalfSuite.ColoredCuts.independent_mean
#print axioms SparseHalfSuite.ColoredCuts.anchor_polynomial_mean
