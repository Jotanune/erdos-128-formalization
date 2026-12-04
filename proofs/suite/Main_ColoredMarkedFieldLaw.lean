import Main_ColoredMarkedOrbit
import Main_ColoredSparseOrbit
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

/-- Each archived divisor is recovered from the integer normalization.
This is the actual marked field, as a function of its representative. -/
theorem marked_field_price (g:MarkAtlas) (a:MarkedSix) (c:Column) (j:Nat) (k:MarkPrimitive) (d:Int)
    (ok:g.matches c a=true) (bound:j<g.factors.size) (outside:j≠0) (entry:(j,k)∈g.rows)
    (unique:(g.rows.map Prod.fst).Nodup) (divisor:atW g.factors j*d=14400000):
    (incidence j c:ℝ)/(d:ℝ)=markedMean (markPrimitiveField k) a:=by
  have numerical:=g.normalized_expectation c a bound ok
  have left:incidence j (g.normalized c)=atW g.factors j*incidence j c:=scale_numerator c _ j
  have point (b:MarkedSix):incidence j (g.labelled b)=markPrimitiveValue k b:=by
    have single:=present_numerator g.rows (fun t=>markPrimitiveValue t b) j k unique entry
    change (if 0=j then (20000:Int) else 0)+incidence j (sparseList g.rows (fun t=>markPrimitiveValue t b))=_
    rw [if_neg outside.symm,zero_add,single]
  simp only [point,left,Int.cast_mul] at numerical
  have normalized:markedMean (fun z=>(markPrimitiveValue k z:ℝ)/20000) a=
      markedMean (fun z=>(markPrimitiveValue k z:ℝ)) a/20000:=by
    simp only [markedMean,symmetrize,div_eq_mul_inv,←Finset.sum_mul];ring
  have law:markedMean (markPrimitiveField k) a=markedMean (fun z=>(markPrimitiveValue k z:ℝ)/20000) a:=by
    simp only [mark_primitive_cast]
  rw [law,normalized,←numerical]
  have trueD: (atW g.factors j:ℝ)*(d:ℝ)=14400000:=by exact_mod_cast divisor
  have nz:(d:ℝ)≠0:=by intro z;rw [z,mul_zero] at trueD;norm_num at trueD
  field_simp
  nlinarith only [congrArg (fun x:ℝ=>(incidence j c:ℝ)*x) trueD]

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_field_price
