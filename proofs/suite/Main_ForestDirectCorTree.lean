import Main_ForestDirectCorDensity
import Main_ForestDirectCorComplete
import Main_ForestDirectSplit
import Main_ForestNeighbourBandCheck
import Main_ForestOuterThreshold

namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions

/-- Each node first intersects its fourth coordinate with the physically necessary
density bounds. Its two closed children share exactly their midpoint face. -/
inductive ClipTree where
  | void
  | outer
  | neighbour (w : Witness)
  | panel (correlated : Bool) (d : PanelParameters) (v : MomentWitness) (n : ℕ)
  | split (axis : Fin 4) (left right : ClipTree)

def clipReady (b : OuterRecord) : Bool := decide (0<b.xl ∧ b.xh<1/2 ∧ 0≤b.ll)

def ClipTree.check : ClipTree → OuterRecord → Bool
  | .void,b => clipReady b && decide ((densityClip b).lh<(densityClip b).ll)
  | .outer,b => let c:=densityClip b
                clipReady b && (decide (c.zl≤c.zh) && c.excludes bandBottom)
  | .neighbour w,b => clipReady b && bandCheck (densityClip b) w
  | .panel corr d v n,b =>
    let r : DirectRow:=⟨densityClip b,d,v,n⟩
    clipReady b && (if corr then anyAccepts r else r.check)
  | .split j l r,b =>
    let pair:=splitRecord (densityClip b) j
    clipReady b && (l.check pair.1 && r.check pair.2)

private theorem clipped_point (b : OuterRecord) {T x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (physical : ForestOuter T x z i L) (ready : clipReady b=true) :
    InBox (coord4 x z i L) (densityClip b).box:=by
  obtain ⟨p,q,r⟩ : 0<b.xl ∧ b.xh<1/2 ∧ 0≤b.ll:=of_decide_eq_true ready
  exact density_clip_fits b fit physical (by exact_mod_cast p) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt.mpr q : (b.xh:ℝ)<((1/2:ℚ):ℝ))) (by exact_mod_cast r)

theorem clip_tree_terminal (tree : ClipTree) (b : OuterRecord) (ok : tree.check b=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : MixedBox (T:ℝ) b.box:=by
  induction tree generalizing b with
  | void =>
    obtain ⟨ready,h⟩:=Bool.and_eq_true_iff.mp ok
    have impossible : ((densityClip b).lh:ℝ)<((densityClip b).ll:ℝ) := Rat.cast_lt.mpr (of_decide_eq_true h : (densityClip b).lh<(densityClip b).ll)
    intro x z i L fit outer _ _
    have c := clipped_point b fit outer ready
    have axis : ((densityClip b).ll:ℝ)≤L ∧ L≤((densityClip b).lh:ℝ):=c 3
    exact (not_lt_of_ge (axis.1.trans axis.2) impossible).elim
  | outer =>
    obtain ⟨ready,h⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨z,excludes⟩:=Bool.and_eq_true_iff.mp h
    intro x z' i L fit outer _ _
    exact (record_excludes (densityClip b) T (outer_test_mono (densityClip b) lo (of_decide_eq_true z) excludes)
      (clipped_point b fit outer ready) outer).elim
  | neighbour w =>
    obtain ⟨ready,h⟩:=Bool.and_eq_true_iff.mp ok
    intro x z i L fit outer _ neigh
    exact (neighbour_band_sound (densityClip b) T w lo hi h (clipped_point b fit outer ready) outer neigh).elim
  | panel corr d v n =>
    obtain ⟨ready,h⟩:=Bool.and_eq_true_iff.mp ok
    intro x z i L fit outer pure _
    have hit:=clipped_point b fit outer ready
    cases corr with
    | false => exact DirectPanels.direct_panel_terminal (densityClip b) d v n h lo hi x z i L hit outer pure
    | true => exact certificate_leaf ⟨densityClip b,d,v,n⟩ h lo hi x z i L hit outer pure
  | split j l r il ir =>
    obtain ⟨ready,h⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp h
    intro x z i L fit outer pure neighbour
    rcases split_record_covers (densityClip b) j (clipped_point b fit outer ready) with hit|hit
    · exact il _ a x z i L hit outer pure neighbour
    · exact ir _ c x z i L hit outer pure neighbour

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.clip_tree_terminal
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.clipped_point
