import Main_ColoredSixLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing DegreeReduction
noncomputable section

inductive PairKind where
  | one | mass | xx | yy | xy | internal | large | crossing | total
deriving Fintype, DecidableEq

variable {I : Type} [Fintype I] [DecidableEq I]
def markShore (S : Finset I) (i : I) : ℝ:=if i∈S then 1 else 0
def markTwo (S T : Finset I) (p : I×I):=markShore S p.1*markShore T p.2
def geoSample (A : M I) (S : Finset I) : PairKind→I×I→ℝ
  | .one,_=>1
  | .mass,p=>markShore S p.1
  | .xx,p=>markTwo S S p
  | .yy,p=>markTwo Sᶜ Sᶜ p
  | .xy,p=>(markTwo S Sᶜ p+markTwo Sᶜ S p)/2
  | .internal,p=>(pairSame A S S p+pairSame A Sᶜ Sᶜ p)/2
  | .large,p=>pairSame A Sᶜ Sᶜ p/2
  | .crossing,p=>(pairSame A S Sᶜ p+pairSame A Sᶜ S p)/2
  | .total,p=>A p.1 p.2/2

def geoValue (A : M I) (w : V I) (S : Finset I) : PairKind→ℝ
  | .one=>1
  | .mass=>value w S
  | .xx=>(value w S)^2
  | .yy=>(value w Sᶜ)^2
  | .xy=>value w S*value w Sᶜ
  | .internal=>insideCost A w S
  | .large=>energy A (shore w Sᶜ)
  | .crossing=>form A (shore w S) (shore w Sᶜ)
  | .total=>energy A w

theorem mark_two_mean (w : V I) (S T : Finset I) :
    average (productLaw w w) (markTwo S T)=value w S*value w T:=by
  have one (B : Finset I) : average w (markShore B)=value w B:=by simp [average,markShore,value,mul_ite]
  rw [product_average]
  have inner (i : I) : average w (fun j=>markTwo S T (i,j))=markShore S i*value w T := by
    change average w (fun j=>markShore S i*markShore T j)=_;rw [avg_scale,one]
  simp_rw [inner]
  rw [show (fun i=>markShore S i*value w T)=(fun i=>value w T*markShore S i) by funext i;ring,avg_scale,one,mul_comm]

theorem geo_mean (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I) (k : PairKind):
    average (productLaw w w) (geoSample A S k)=geoValue A w S k := by
  let π:=productLaw w w
  have half (a b : V (I×I)) : average π (fun p=>(a p+b p)/2)=(average π a+average π b)/2 := by
    rw [show (fun p=>(a p+b p)/2)=(fun p=>(1/2:ℝ)*(a+b) p) by funext p;simp only [Pi.add_apply];ring,avg_scale,map_add];ring
  obtain ⟨mx,ic,lc,_,ec⟩:=pair_observables A w hw S
  cases k with
  | one => exact avg_constant π (product_probability hw hw) 1
  | mass => exact mx
  | xx => simpa [geoSample,geoValue,pow_two] using mark_two_mean w S S
  | yy => simpa [geoSample,geoValue,pow_two] using mark_two_mean w Sᶜ Sᶜ
  | xy => change average π (fun p=>(_+_)/2)=_;rw [half,mark_two_mean,mark_two_mean];unfold geoValue;ring
  | internal => exact ic
  | large => exact lc
  | crossing =>
    change average π (fun p=>(_+_)/2)=_
    rw [half,pair_payment,pair_payment,form_symm sy (shore w Sᶜ) (shore w S)];unfold geoValue;ring
  | total => exact ec

theorem geo_linear_mean (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I) (c : PairKind→ℝ) :
    average (productLaw w w) (fun p=>∑ k,c k*geoSample A S k p)=∑ k,c k*geoValue A w S k := by
  rw [avg_sum];simp_rw [avg_scale,geo_mean A sy w hw S]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.mark_two_mean
#print axioms SparseHalfSuite.ColoredCuts.geo_mean
#print axioms SparseHalfSuite.ColoredCuts.geo_linear_mean
