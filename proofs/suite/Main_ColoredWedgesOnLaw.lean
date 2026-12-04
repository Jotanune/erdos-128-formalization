import Main_ColoredWedgeSigns
import Main_ColoredWedgeMoment
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.Wedge
open Cuts DegreeReduction CubicLaw Minimum PentagonGluing
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem Budget.on_law (p : Budget) (r : CutPrices) (ok : r.check=true) (pass : p.check r=true)
    (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w) (tf : R4Sphere.TF (matrixOf E))
    (minimum : ∀ U,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w U)
    (cap : ∀ i,row (matrixOf E) w i≤919/2500) {x z L : ℝ} (xp : 0<x) (small : x<1/2) (mass : value w S=x)
    (j : energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (crossing : form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L)
    (dom : PriceDomain r.region x z (insideCost (matrixOf E) w S) L)
    (bad : (489/20000:ℝ)≤beta (matrixOf E) w) (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (key : (Fin 6→I)→K) (rep : K→ColourSix) (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s)
    (rule : WedgeRow):
    let π:=typeMass (sample w 6) key
    let a:=p.coefficients rule
    0≤average π (fun k=>(a.1:ℝ)+(a.2.1:ℝ)*featureMean (wedgeFeature false) (rep k)+
      (a.2.2:ℝ)*featureMean (wedgeFeature true) (rep k)):=by
  intro π a
  let obs (inside : Bool) (k:K):=featureMean (wedgeFeature inside) (rep k)
  change 0≤average π (((fun _=>(a.1:ℝ))+(fun k=>(a.2.1:ℝ)*obs false k))+(fun k=>(a.2.2:ℝ)*obs true k))
  rw [map_add,map_add,avg_constant π (type_law _ (sample_law w hw 6) key),avg_scale,avg_scale]
  have pay:=p.cut_prices r ok pass (matrixOf E) tf w hw S minimum cap xp small mass j crossing dom bad bi tri rule
  simpa only [π,obs,wedge_row_mean E S w hw false key rep model,wedge_row_mean E S w hw true key rep model,
    Bool.false_eq_true,if_false,if_true] using (show 0≤(a.1:ℝ)+(a.2.1:ℝ)*
        (∑ i,shore w Sᶜ i*row (matrixOf E) (shore w S) i*row (matrixOf E) (shore w S) i)+
        (a.2.2:ℝ)*(∑ i,shore w Sᶜ i*row (matrixOf E) (shore w Sᶜ) i*row (matrixOf E) (shore w S) i) from pay)
end
end SparseHalfSuite.ColoredCuts.Wedge
#print axioms SparseHalfSuite.ColoredCuts.Wedge.Budget.on_law
