import Main_ColoredPhysicalPrices
import Main_ColoredPrimaryQuota
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def moveNumerator (e same : Bool):ℤ:=if e then (if same then -1 else 1) else 0
def degreeNumerator (e : Bool):ℤ:=919-(if e then 2500 else 0)

theorem integer_degree_prices (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I)
    (hw : capacities w) (positive : ∀ i,0<w i) (sy : symm (matrixOf E)) (ir : Irreflexive E)
    (minimum : ∀ U,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w U)
    (cap : ∀ i,row (matrixOf E) w i≤919/2500) (a : V (Fin 5→I)) (non : ∀ u,0≤a u) :
    0≤average (sample w 6) (fun v=>a (dropSite v)*
      ((moveNumerator (decide (E (v 0) (v 5))) (decide (v 0∈S ↔ v 5∈S)):ℤ):ℝ)) ∧
    0≤average (sample w 6) (fun v=>a (dropSite v)*
      (((degreeNumerator (decide (E (v 0) (v 5))):ℤ):ℝ)/2500)):=by
  have pay:=localized_site_rows (matrixOf E) sy (fun i=>by simp [matrixOf,ir i]) w hw positive S minimum cap a non
  have shift (i j:I) : ((moveNumerator (decide (E i j)) (decide (i∈S ↔ j∈S)):ℤ):ℝ)=
      (if (i∈S ↔ j∈S) then -matrixOf E i j else matrixOf E i j):=by
    by_cases edge:E i j <;> by_cases same:(i∈S ↔ j∈S) <;> norm_num [moveNumerator,matrixOf,edge,same]
  have deg (i j:I) : ((degreeNumerator (decide (E i j)):ℤ):ℝ)/2500=919/2500-matrixOf E i j:=by
    by_cases edge:E i j <;> norm_num [degreeNumerator,matrixOf,edge]
  simpa only [shift,deg] using pay

theorem flagged_large_shore (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I)
    (big : 1/2≤value w Sᶜ) {T : ℝ} (bad : T≤beta A w) (a : V (Fin 4→I)) (non : ∀ u,0≤a u):
    0≤average (sample w 6) (fun v=>a (dropSite (dropSite v))*(geoSample A S .large (v 4,v 5)-
      (4*T)*geoSample A S .yy (v 4,v 5))) := by
  apply marked_last_pair w hw a non (fun _ i j=>geoSample A S .large (i,j)-(4*T)*geoSample A S .yy (i,j))
  intro u
  change 0≤average (productLaw w w) (geoSample A S .large-(fun p=>(4*T)*geoSample A S .yy p))
  rw [map_sub,avg_scale,geo_mean A sy w hw S .large,geo_mean A sy w hw S .yy]
  exact sub_nonneg.mpr (proportional_shore A sy hw Sᶜ (show (∑ i,shore w Sᶜ i)=value w Sᶜ from (fun B : Finset I=>(show (∑ i,shore w B i)=value w B by simp [shore,value])) Sᶜ) big bad)

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.integer_degree_prices
#print axioms SparseHalfSuite.ColoredCuts.flagged_large_shore
