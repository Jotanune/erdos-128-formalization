import Main_ForestDirectCorTreeDecode
import Main_ForestNumericWitness

namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions

/-- Referenced boxes have separate numerical receipts. The geometric lookup
does not repeat a costly polynomial certificate at each leaf which it covers. -/
inductive LinkedTree where
  | plain (t : ClipTree)
  | cited (k : ℕ)
  | split (j : Fin 4) (l r : LinkedTree)

def LinkedTree.check (regions : List OuterRecord) : LinkedTree → OuterRecord → Bool
  | .plain t,b=>t.check b
  | .cited k,b=>clipReady b && (regions[k]?).any (fun c=>fitsBox (densityClip b).box c.box)
  | .split j l r,b=>
    let c:=splitRecord (densityClip b) j
    clipReady b && (l.check regions c.1 && r.check regions c.2)

private theorem ready_point (b : OuterRecord) {T x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (phys : ForestOuter T x z i L) (ready : clipReady b=true) :
    InBox (coord4 x z i L) (densityClip b).box:=by
  obtain ⟨px,hx,dl⟩ : 0<b.xl ∧ b.xh<1/2 ∧ 0≤b.ll:=of_decide_eq_true ready
  exact density_clip_fits b fit phys (by exact_mod_cast px)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt.mpr hx : (b.xh:ℝ)<((1/2:ℚ):ℝ)))
    (by exact_mod_cast dl)

theorem linked_tree_sound (regions : List OuterRecord) (t : LinkedTree) (b : OuterRecord)
    (accepted : t.check regions b=true) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop)
    (laws : ∀ c∈regions,MixedBox (T:ℝ) c.box):MixedBox (T:ℝ) b.box:=by
  induction t generalizing b with
  | plain t=>exact clip_tree_terminal t b accepted lo hi
  | cited k=>
    obtain ⟨ok,checked⟩:=Bool.and_eq_true_iff.mp accepted
    cases reading : regions[k]? with
    | none=>simp [reading] at checked
    | some row=>
      have fitted : fitsBox (densityClip b).box row.box=true:=by simpa [reading] using checked
      have present : row∈regions:=List.mem_of_getElem? reading
      intro x z i L fit outer pure neighbour
      exact laws row present x z i L (inherits_box (fits_box_sound fitted) (ready_point b fit outer ok)) outer pure neighbour
  | split j l r il ir=>
    obtain ⟨ok,both⟩:=Bool.and_eq_true_iff.mp accepted
    obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp both
    intro x z i L fit outer pure neighbour
    rcases split_record_covers (densityClip b) j (ready_point b fit outer ok) with hit|hit
    · exact il _ a x z i L hit outer pure neighbour
    · exact ir _ c x z i L hit outer pure neighbour

def linkedStep (stack : List LinkedTree) (token : String) : Option (List LinkedTree):=do
  let split (j : Fin 4) := match stack with
    | r::l::rest=>some (.split j l r::rest)
    | _ => none
  match token with
  | "s0"=>split 0 | "s1"=>split 1 | "s2"=>split 2 | "s3"=>split 3
  | _=>
    if token.startsWith "j" then return .cited (←(token.drop 1).toNat?)::stack
    match ←clipStep [] token with
    | [t]=>return .plain t::stack
    | _=>none

def readLinked (s : String) : Option (OuterRecord × LinkedTree):=do
  match s.splitOn "@" with
  | [b,ops] =>
    let box ←readDirectBox (←readClipFractions b)
    match ←(ops.splitOn "|").foldlM linkedStep [] with
    | [t]=>return (box,t)
    | _=>none
  | _=>none

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.linked_tree_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.ready_point
