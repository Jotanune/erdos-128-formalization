import Main_ForestCenteredTerminal
import Main_ForestJointDecode
import Main_ForestPureThreshold
import Main_ForestDirectCorComplete
namespace SparseHalfSuite.Cuts
open Forest ForestArithmetic NeighbourExpressions DirectPanels DirectPanels.DegreeTape

/-- All constructors carry finite rational data. Closure on graph parameters
is a consequence of the check and never a field of an input record. -/
inductive NumericLeaf where
  | outer (box : OuterRecord)
  | pureMoment (box : OuterRecord)
  | neighbour (box : OuterRecord) (w : Witness)
  | direct (record : DirectRow)
  | correlatedDirect (record : DirectRow)
  | joint (record : JointRecord)
  | smooth (record : JointRecord) (axes : List (Fin 6))

def NumericLeaf.region : NumericLeaf→OuterRecord
  | .outer b | .pureMoment b | .neighbour b _=>b
  | .direct row | .correlatedDirect row=>row.region
  | .joint row | .smooth row _=>row.region

def NumericLeaf.test : NumericLeaf→Bool
  | .outer b=>decide (b.zl≤b.zh) && b.excludes bandBottom
  | .pureMoment b=>b.pureBand bandBottom bandTop
  | .neighbour b w=>bandCheck b w
  | .direct r=>r.check
  | .correlatedDirect r=>Correlated.anyAccepts r
  | .joint r=>r.test
  | .smooth r axes=>rawTerminal (.centered axes) r.region r.energy r.left r.right r.fixed
      r.residual r.absolute r.cells

def fitsBox (small big : Box):Bool:=
  (List.finRange 4).all (fun k=>decide (big.lower k≤small.lower k ∧ small.upper k≤big.upper k))

theorem fits_box_sound {small big : Box} (h : fitsBox small big=true):BoxWithin small big:=by
  intro j
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))

theorem numeric_leaf_sound (r : NumericLeaf) {box : Box} (fit : fitsBox box r.region.box=true)
    (test : r.test=true) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):MixedBox (T:ℝ) box:=by
  have within:=fits_box_sound fit
  intro x z i L point outer pure neighbour
  have inside:=inherits_box within point
  cases r with
  | outer b=>
    simp only [NumericLeaf.test,Bool.and_eq_true,decide_eq_true_eq] at test
    exact False.elim (record_excludes b T (outer_test_mono b lo test.1 test.2) inside outer)
  | pureMoment b=>
    exact False.elim (pure_record_excludes b T (pure_band_sound b lo hi test) inside outer pure)
  | neighbour b w=>
    exact False.elim (neighbour_band_sound b T w lo hi test inside outer neighbour)
  | direct r=>
    exact direct_panel_terminal r.region r.panel r.moment r.pieces test lo hi x z i L inside outer pure
  | correlatedDirect r=>
    exact Correlated.certificate_leaf r test lo hi x z i L inside outer pure
  | joint r=>
    exact archived_terminal_sound .cached r.region r.energy r.left r.right r.fixed r.residual r.absolute
      r.cells test lo hi x z i L inside outer pure
  | smooth r axes=>
    exact raw_terminal_sound (.centered axes) r.region r.energy r.left r.right r.fixed r.residual r.absolute
      r.cells test lo hi x z i L inside outer pure
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.fits_box_sound
#print axioms SparseHalfSuite.Cuts.numeric_leaf_sound
