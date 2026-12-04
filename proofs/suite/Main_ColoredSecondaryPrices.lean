import Main_ColoredFourLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def diagPrice (A : M I) (S : Finset I) (p : I×I):=pairSame A S S p/2
def crossPrice (A : M I) (S B : Finset I) (p : I×I) := (pairSame A S B p+pairSame A B S p)/2
theorem diag_price_mean (A : M I) (w : V I) (S : Finset I) :
    average (productLaw w w) (diagPrice A S)=energy A (shore w S) := by
  rw [show diagPrice A S=(fun p=>(1/2:ℝ)*pairSame A S S p) by funext p;unfold diagPrice;ring,avg_scale,pair_payment]
  unfold energy R4Rounding.cost;ring
theorem cross_price_mean (A : M I) (sy : symm A) (w : V I) (S V : Finset I) :
    average (productLaw w w) (crossPrice A S V)=form A (shore w S) (shore w V) := by
  rw [show crossPrice A S V=(fun p=>(1/2:ℝ)*(pairSame A S V+pairSame A V S) p) by funext p;simp only [crossPrice,Pi.add_apply];ring,
      avg_scale,map_add,pair_payment,pair_payment,form_symm sy (shore w V) (shore w S)]
  ring

def secondaryBase {I : Type} (other : Bool) (θ : ℝ) (u a b xa ab : V I) : V I:=
  if other then (fun p=>(1-θ)^2*a p)+(fun p=>(1-θ)*ab p)+b
  else u+(fun p=>θ*xa p)+(fun p=>θ^2*a p)
def secondaryLine {I : Type} (other : Bool) (θ : ℝ) (b xb ab : V I) : V I :=
  if other then (fun p=> (-(1-θ))*ab p)-(fun p=>2*b p) else xb+(fun p=>θ*ab p)
def sampledQuota (S U : Finset I) (θ : ℝ) : V I:=(fun _=>1/2)-memberPay S-(fun i=>θ*memberPay U i)

theorem quota_sample_mean (w : V I) (hw : capacities w) (S U : Finset I) (θ : ℝ) :
    average w (sampledQuota S U θ)=1/2-value w S-θ*value w U:=by
  simp only [sampledQuota,map_sub,avg_constant w hw,avg_scale,member_mass]

def secondarySample (A : M I) (S U V H : Finset I) (θ T : ℝ) (center other : Bool) :=
  pricePolynomial center
    (secondaryBase other θ (diagPrice A S) (diagPrice A U) (diagPrice A V) (crossPrice A S U) (crossPrice A U V))
    (secondaryLine other θ (diagPrice A V) (crossPrice A S V) (crossPrice A U V))
    (diagPrice A V) (memberPay V) (sampledQuota S U θ) (memberPay H) T ∘ fourPairs I

theorem secondary_sample_mean (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S U V H : Finset I)
    (θ T : ℝ) (center other : Bool) :
    let m:=value w V
    let t:=1/2-value w S-θ*value w U
    let a:=energy A (shore w U)
    let e:=energy A (shore w V)
    let cross:=form A (shore w U) (shore w V)
    let base:=if other then (1-θ)^2*a+(1-θ)*cross+e else
      energy A (shore w S)+θ*form A (shore w S) (shore w U)+θ^2*a
    let line:=if other then -(1-θ)*cross-2*e else form A (shore w S) (shore w V)+θ*cross
    average (sample w 4) (secondarySample A S U V H θ T center other)=
      if center then ((base-T)*m+t*line+(163/500)*t^3)*value w H else (base-T)*m^2+t*m*line+t^2*e := by
  intro m t a e cross base line
  unfold secondarySample;rw [price_polynomial_mean w hw]
  cases other <;> simp only [secondaryBase,secondaryLine,Bool.false_eq_true,ite_true,ite_false,map_add,map_sub,avg_scale,
    diag_price_mean,cross_price_mean A sy,member_mass,quota_sample_mean w hw,m,t,a,e,cross,base,line]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.diag_price_mean
#print axioms SparseHalfSuite.ColoredCuts.cross_price_mean
#print axioms SparseHalfSuite.ColoredCuts.quota_sample_mean
#print axioms SparseHalfSuite.ColoredCuts.secondary_sample_mean
