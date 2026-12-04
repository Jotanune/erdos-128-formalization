import Main_ForestDirectCorTree
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions

def readClipFractions (s : String) : Option (List ℚ):=(s.splitOn ",").mapM readQuotient

def readClipNeighbour (s : String) : Option Witness:=do
  match ←readClipFractions s with
  | [a,b] => return .quadratic a b
  | [a,b,c,d,e,f,g,h,i,j,k] => return .marked ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  | _ => none

def readClipPanel (corr : Bool) (s : String) : Option ClipTree:=do
  match s.splitOn ";" with
  | [a,b,c,n] => return .panel corr (←readParameters (←readRationalPanel (←readClipFractions a))
      (←readClipFractions b)) (←readMoment (←readClipFractions c)) (←n.toNat?)
  | _ => none

def clipStep (stack : List ClipTree) (token : String) : Option (List ClipTree):=do
  let split (j : Fin 4) := match stack with
    | r::l::rest=>some (.split j l r::rest)
    | _ => none
  match token.splitOn ":" with
  | ["v"] => return .void::stack
  | ["o"] => return .outer::stack
  | ["n",s] => return .neighbour (←readClipNeighbour s)::stack
  | ["c",s] => return (←readClipPanel true s)::stack
  | ["p",s] => return (←readClipPanel false s)::stack
  | ["s0"] => split 0
  | ["s1"] => split 1
  | ["s2"] => split 2
  | ["s3"] => split 3
  | _ => none

def readClipRow (s : String) : Option (OuterRecord × ClipTree):=do
  match s.splitOn "@" with
  | [b,ops] =>
    let box ←readDirectBox (←readClipFractions b)
    match ←(ops.splitOn "|").foldlM clipStep [] with
    | [tree] => return (box,tree)
    | _ => none
  | _ => none

def readClipTable (s : String) := (s.splitOn "#").mapM readClipRow
def clipTable (s : String) (size : ℕ) : Bool:=
  match readClipTable s with
  | some rows => decide (rows.length=size) && rows.all (fun r=>r.2.check r.1)
  | none => false

theorem clip_table_terminal {s : String} {count : ℕ} (h : clipTable s count=true)
    {rows : List (OuterRecord × ClipTree)} (decoded : readClipTable s=some rows)
    {r : OuterRecord × ClipTree} (member : r∈rows) {cell : Box} (inside : BoxWithin cell r.1.box)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):MixedBox (T:ℝ) cell:=by
  have check : rows.all (fun q=>q.2.check q.1)=true :=
    (show rows.length=count ∧ rows.all (fun q=>q.2.check q.1)=true by simpa [clipTable,decoded] using h).2
  intro x z i L point outer pure neigh
  exact clip_tree_terminal r.2 r.1 (List.all_eq_true.mp check r member) lo hi
    x z i L (inherits_box inside point) outer pure neigh

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.clip_table_terminal
