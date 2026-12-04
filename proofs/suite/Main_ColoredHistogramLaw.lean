import Main_ColoredGramOrbitCheck
import Main_ColoredCollectionSemantics
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

theorem incidence_append (k:Nat) (u v:Column):incidence k (u++v)=incidence k u+incidence k v:=by
  simp [incidence,List.map_append,List.sum_append]

theorem incidence_flatMap {α:Type} (k:Nat) (draws:List α) (f:α→Column):
    incidence k (draws.flatMap f)=(draws.map (fun v=>incidence k (f v))).sum:=by
  induction draws with
  | nil=>simp [incidence]
  | cons h t ih=>simp only [List.flatMap_cons,incidence_append,ih,List.map_cons,List.sum_cons]

/-- Every evaluated bucket is an integer orbit numerator of the actual
unlabelled representative. This formula applies to sparse signed features. -/
theorem labelled_histogram (k:Nat) (a:ColourSix) (f:ColourSix→Column):
    (incidence k ((List.range 720).flatMap (fun p=>f (pullLabels a (archive.mapF p)))):ℝ)/720=
      featureMean (fun v=>(incidence k (f v):ℝ)) a:=by
  rw [incidence_flatMap,range_sum,enumeration_mean]
  apply congrArg (fun x:ℝ=>x/720)
  push_cast
  let price (v:Nat):ℝ:=(incidence k (f (pullLabels a (archive.mapF v))):ℝ)
  change (∑ p∈range 720,price p)=∑ p:Fin 720,price p.val
  exact (Fin.sum_univ_eq_sum_range price 720).symm

theorem normalized_orbit (g:GramAtlas) (a:ColourSix) (c:Column) (ok:g.matches a c=true)
    {k:Nat} (bound:k<2*g.factors.size):
    (incidence k (g.raw c):ℝ)/720=featureMean (fun v=>(incidence k (g.labelled v):ℝ)) a:=by
  rw [g.orbit_counts a c ok bound]
  exact labelled_histogram k a g.labelled

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.incidence_append
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.incidence_flatMap
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.labelled_histogram
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.normalized_orbit
