import Main_ColoredPrimaryOrbit
import Main_ColoredSparseOrbit
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def primaryFactor (j:Nat):Int:=atW baseAtlas.factors j+
    (if atW geoAtlas.factors j=1 then 1 else 0)+atW ordinaryAtlas.factors j

theorem keep_numerator (c:Column) (m:Nat→Bool) (j:Nat):
    incidence j (c.filter (fun e=>m e.1))=(if m j then 1 else 0)*incidence j c:=by
  induction c with
  | nil=>simp [incidence]
  | cons p ys ih=>
    rcases p with ⟨k,v⟩
    by_cases h:k=j <;> cases f:m k <;> cases t:m j <;> simp_all [incidence]

theorem primary_raw_factor (c:Column) (j:Nat):
    incidence j (primaryRaw c)=primaryFactor j*incidence j c:=by
  simp only [primaryRaw,incidence_append,BaseAtlas.normalized,GeoAtlas.normalized,OrdinaryAtlas.normalized,
    filtered_scale,primaryFactor,add_mul]
  have eq:=keep_numerator c (fun k=>decide (atW geoAtlas.factors k=1)) j
  rw [eq]
  simp only [decide_eq_true_eq]

theorem primary_field_price (c:Column) (a:ColourSix) (raw:primaryCheck c a=true) {j:Nat} (bound:j<23715)
    (field:ColourSix→ℝ) (scale d:Int) (nonzero:scale≠0) (den:primaryFactor j*d=720*scale)
    (item:∀ v,(incidence j (primaryLabel v):ℝ)=(scale:ℝ)*field v):
    (incidence j c:ℝ)/(d:ℝ)=featureMean field a:=by
  have pay:=primary_sound c a bound raw
  simp only [primary_raw_factor,Int.cast_mul,item] at pay
  have constant:featureMean (fun v=>(scale:ℝ)*field v) a=(scale:ℝ)*featureMean field a:=by
    simp only [featureMean,symmetrize,←Finset.mul_sum];ring
  rw [constant] at pay
  have ratio:(primaryFactor j:ℝ)*(d:ℝ)=720*(scale:ℝ):=by exact_mod_cast den
  have sn:(scale:ℝ)≠0:=by exact_mod_cast nonzero
  have dn:(d:ℝ)≠0:=by intro z;rw [z,mul_zero] at ratio;exact sn (by linarith only [ratio])
  apply (div_eq_iff dn).mpr
  apply mul_left_cancel₀ sn
  linear_combination (norm := ring_nf) (d:ℝ)*pay - (incidence j c:ℝ)/720*ratio

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.keep_numerator
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.primary_raw_factor
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.primary_field_price
