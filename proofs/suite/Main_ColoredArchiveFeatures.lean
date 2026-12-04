import Main_ColoredRootRows
import Main_ColoredReferenceOrbit
import Main_ColoredCubicOrbit
import Main_ColoredCycleRows
import Main_ColoredMarkedRows
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section

/-- All named features in one ordinary six-point law. The three Boolean flags
on an ordered root specify its two shores and their adjacency. -/
inductive PlainPrice where
  | floor | crossing | window | swap
  | parity | cubic (other : Bool) | reference (two adjacent centered other : Bool)

def PlainPrice.field (k : PlainPrice) (side partner adjacent : Bool) (T cap : ℝ):ColourSix→ℝ:=
  match k with
  | .floor=>rootFloor side partner adjacent T
  | .crossing=>rootCross side partner adjacent T
  | .window=>rootWindow side partner adjacent cap T
  | .swap=>swapRow side partner adjacent
  | .parity=>cycleParity
  | .cubic other=>cubicFeature other T
  | .reference a b c d=>referenceFeature a b c d T

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem plain_feature_prices (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E)
    (hm : ∀ p,capacities p → beta (matrixOf E) p≤beta (matrixOf E) w)
    (positive : ∀ i,0<w i) (minimal : ∀ U,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w U)
    (bad : (489/20000:ℝ)≤beta (matrixOf E) w) (cap : ∀ i,row (matrixOf E) w i≤919/2500)
    (pos : 0<value w S) (band : value w S≤4339/10000)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s)
    (k : PlainPrice) (side partner adjacent : Bool) :
    0≤average (typeMass (sample w 6) key) (fun d=>featureMean (k.field side partner adjacent (489/20000) (919/2500)) (rep d)):=by
  have triangle:=Deletion.matrix_triangle E sy ir tf
  have roots:=ordered_root_rows E S w hw sy ir hm positive minimal bad cap key rep model side partner adjacent
  cases k with
  | floor=>exact roots.1
  | crossing=>exact roots.2.1
  | window=>exact roots.2.2.1
  | swap=>exact roots.2.2.2
  | parity=>exact (physical_cycle_rows E S w hw sy ir tf key rep model).1
  | cubic c=>exact unmarked_cubic_rows E S w hw triangle bad pos band bi tri key rep model c
  | reference n a b c=>exact anchored_orbit_rows E S w hw triangle (by norm_num) bad (by linarith only [band]) bi tri key rep model n a b c

inductive MarkPrice where
  | threshold (marked partner edge : Bool)
  | buy (marked complement : Bool) (rate : Fin 3)
  | saturated (complement : Bool)
  | regime (large : Bool)

def MarkPrice.field (k : MarkPrice) (T : ℝ): MarkedSix→ℝ:=
  match k with
  | .threshold m p e=>thresholdRow m p e
  | .buy m c r=>buyFeature m c (r.val:ℝ) T
  | .saturated c=>saturationFeature c T
  | .regime _=>markRegime

def MarkPrice.sign (k : MarkPrice):ℝ:=match k with
  | .regime false=> -1
  | _=>1

def MarkPrice.allowed (k : MarkPrice) (amount quota : ℝ):Prop:=match k with
  | .saturated _ | .regime false=>amount≤quota
  | .buy true _ _ | .regime true=>quota≤amount
  | _=>True

theorem marked_feature_prices (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (tf : R4Sphere.TF (matrixOf E)) (bad : (489/20000:ℝ)≤beta (matrixOf E) w) (xs : value w S<1/2)
    (key : (Fin 6→I)→K) (rep : K→MarkedSix)
    (model : ∀ u,∃ s : Equiv.Perm (Fin 6),markObservation E S (majorityMark (matrixOf E) w S) u=markedPull (rep (key u)) s)
    (k : MarkPrice) (h : k.allowed (value w (majorityMark (matrixOf E) w S)) (1/2-value w S)):
    0≤k.sign*average (typeMass (sample w 6) key) (fun d=>markedMean (k.field (489/20000)) (rep d)):=by
  have rows:=physical_marked_rows E S w hw tf (489/20000) (by norm_num) bad xs key rep model
  cases k with
  | threshold m p e=>simpa only [MarkPrice.field,MarkPrice.sign,one_mul] using rows.2.2.1 m p e
  | buy m c r=>
    have h0 : 0≤(r.val:ℝ):=by positivity
    have h2 : (r.val:ℝ)≤2:=by exact_mod_cast Nat.le_of_lt_succ r.isLt
    cases m with
    | false=>simpa only [MarkPrice.field,MarkPrice.sign,one_mul] using rows.2.2.2.1 c r.val h0 h2
    | true=>simpa only [MarkPrice.field,MarkPrice.sign,one_mul] using rows.2.2.2.2.2 h c r.val h0 h2
  | saturated c=>simpa only [MarkPrice.field,MarkPrice.sign,one_mul] using rows.2.2.2.2.1 h c
  | regime b=>
    cases b <;> simp only [MarkPrice.sign,MarkPrice.field,one_mul,neg_one_mul,rows.2.1] <;> simpa only [MarkPrice.allowed,neg_sub,sub_nonneg] using h

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.plain_feature_prices
#print axioms SparseHalfSuite.ColoredCuts.marked_feature_prices
