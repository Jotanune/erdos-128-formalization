import Main_ColoredDual
import Main_ForestRoots
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def pairSame (A : M I) (s t : Finset I) (p : I×I) : ℝ :=
  if p.1∈s ∧ p.2∈t then A p.1 p.2 else 0

theorem pair_payment (A : M I) (w : V I) (s t : Finset I) :
    average (productLaw w w) (pairSame A s t)=form A (shore w s) (shore w t) := by
  change (∑ p,w p.1*w p.2*pairSame A s t p)=_
  rw [Fintype.sum_prod_type];unfold form row;simp_rw [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a : i∈s <;> by_cases b : j∈t <;> simp [pairSame,shore,a,b];ring

theorem pair_observables (A : M I) (w : V I) (hw : capacities w) (s : Finset I) :
    let π := productLaw w w
    let x (p : I×I) := if p.1∈s then (1:ℝ) else 0
    let u := pairSame A s s
    let j := pairSame A sᶜ sᶜ
    let c := pairSame A s sᶜ
    average π x=value w s ∧ average π (fun p=>(u p+j p)/2)=insideCost A w s ∧
    average π (fun p=>j p/2)=energy A (shore w sᶜ) ∧
    average π c=form A (shore w s) (shore w sᶜ) ∧ average π (fun p=>A p.1 p.2/2)=energy A w := by
  intro π x u j c
  have simple : ∀ F : V (I×I),average π (fun p=>F p/2)=average π F/2 := by
    intro F;rw [show (fun p=>F p/2)=(fun p=>(1/2:ℝ)*F p) by funext p;ring,avg_scale];ring
  have sum : average π (fun p=>u p+j p)=average π u+average π j := (average π).map_add u j
  have pr : average π (fun p=>A p.1 p.2)=form A w w := by
    have bill := pair_payment A w univ univ
    have mask : pairSame A univ univ=(fun p=>A p.1 p.2) := by funext p;simp [pairSame]
    have full : shore w univ=w := by funext k;simp [shore]
    simpa only [mask,full] using bill
  constructor
  · rw [show average π x=average w (fun a=>average w (fun _=>if a∈s then 1 else 0)) from product_average w w x]
    simp_rw [avg_constant w hw];simp [average,value,mul_ite]
  · rw [simple,simple,simple,sum,pr,pair_payment A w s s,pair_payment A w sᶜ sᶜ,pair_payment A w s sᶜ]
    unfold insideCost energy R4Rounding.cost
    exact ⟨by ring,rfl,rfl,rfl⟩

theorem disjoint_pair_localizer {Ω : Type} [Fintype Ω] (π : V Ω) (law : capacities π)
    (F mark : V Ω) {a b : ℝ} (low : a≤average π F) (high : average π F≤b)
    (positive : ∀ o,0≤mark o) :
    0≤average (productLaw π (productLaw π π))
      (fun p=>(F p.1-a)*(b-F p.2.1)*mark p.2.2) := by
  let m := average π mark
  have m0 : 0≤m := sum_nonneg fun o _=>mul_nonneg (law.1 o) (positive o)
  have ex₁ : average π (fun u=>F u-a)=average π F-a := by
    change average π (F-(fun _=>a))=_;rw [map_sub,avg_constant π law]
  have ex₂ : average π (fun v=>b-F v)=b-average π F := by
    change average π ((fun _=>b)-F)=_;rw [map_sub,avg_constant π law]
  rw [product_average]
  have inner (u : Ω) : average (productLaw π π) (fun p=>(F u-a)*(b-F p.1)*mark p.2)=
      ((b-average π F)*m)*(F u-a) := by
    rw [product_average]
    have right (v : Ω) : average π (fun z=>(F u-a)*(b-F v)*mark z)=((F u-a)*m)*(b-F v) := by
      rw [avg_scale];dsimp [m];ring
    change average π (fun v=>average π (fun z=>(F u-a)*(b-F v)*mark z))=_
    simp_rw [right];rw [avg_scale,ex₂];ring
  change 0≤average π (fun u=>average (productLaw π π) (fun p=>(F u-a)*(b-F p.1)*mark p.2))
  simp_rw [inner];rw [avg_scale,ex₁]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr high) m0) (sub_nonneg.mpr low)
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.pair_payment
#print axioms SparseHalfSuite.ColoredCuts.pair_observables
#print axioms SparseHalfSuite.ColoredCuts.disjoint_pair_localizer
