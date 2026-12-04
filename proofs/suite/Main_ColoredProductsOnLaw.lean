import Main_ColoredProductFactors
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Price a geometric product on an already chosen law. In particular the
assignment can be the unmarked owner of the independently marked type. -/
theorem products_on_law (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : symm (matrixOf E)) (tbl : GeometricTable K) (assign : (Fin 6→I)→K)
    (model : ∀ u,∃ t,observation E S u=renameSix (tbl.representative (assign u)) t)
    (r : CutPrices) (ok : r.check=true) {x z L : ℝ} (mass : value w S=x)
    (j : energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (crossing : form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L)
    (d : PriceDomain r.region x z (insideCost (matrixOf E) w S) L) (f : IntervalField) (tag : ℕ):
    0≤(fieldScale r f:ℝ)*average (typeMass (sample w 6) assign)
      (geoCombination tbl (fun k=>(boundFactor r f false k:ℝ)) (fun k=>(boundFactor r f true k:ℝ)) tag):=by
  let A:=matrixOf E
  let left k:ℝ:=boundFactor r f false k
  let right k:ℝ:=boundFactor r f true k
  have one (k l : PairKind):average (typeMass (sample w 6) assign) (fun d=>(tbl.count k l tag d:ℝ)/2880)=
      geoValue A w S k*geoValue A w S l*average (productLaw w w) (pairClass E S tag):=by
    rw [type_integral]
    have same (u : Fin 6→I):tbl.count k l tag (assign u)=orbitNumerator k l tag (observation E S u):=by
      obtain ⟨perm,pay⟩:=model u
      rw [tbl.exact_entry,pay,orbit_invariant]
    simp_rw [same]
    exact geometric_orbit_average E S w hw sy k l tag
  have b:=product_factors r ok d f
  apply mul_nonneg b.1.le
  change 0≤average (typeMass (sample w 6) assign) (geoCombination tbl left right tag)
  unfold geoCombination
  simp_rw [avg_sum,avg_scale,one]
  have eq:=cut_pair_coordinates A sy w hw S mass j crossing
  have expand : (∑ k,∑ l,(left k*right l)*(geoValue A w S k*geoValue A w S l*average (productLaw w w) (pairClass E S tag)))=
      (∑ k,left k*geoValue A w S k)*(∑ l,right l*geoValue A w S l)*average (productLaw w w) (pairClass E S tag):=by
    rw [sum_mul_sum,Finset.sum_mul];apply sum_congr rfl;intro k _
    rw [sum_mul];apply sum_congr rfl;intro l _;ring
  rw [expand]
  apply product_row_nonnegative E w hw S _ _ tag <;> rw [eq]
  · exact b.2 false
  · exact b.2 true
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.products_on_law
