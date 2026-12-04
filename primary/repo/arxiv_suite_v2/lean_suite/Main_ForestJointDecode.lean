import Main_ForestArchivedDegreeTerminal
import Main_ForestDirectDecode
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic

structure JointRecord where
  region : OuterRecord
  energy : PanelParameters
  left : Multipliers
  right : Multipliers
  fixed : Bool
  residual : List Slab
  absolute : List Slab
  cells : ℕ

def JointRecord.test (r : JointRecord):Bool:=
  archivedTerminal .cached r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells

def readSlabRule (s : String):Option SlabRule:=do
  match s with
  | "0"=>return .vacant
  | "1"=>return .endpoint .one
  | "2"=>return .endpoint .capacity
  | "3"=>return .endpoint .lowerHalf
  | "4"=>return .endpoint .tail
  | "5"=>return .endpoint .flip
  | "6"=>return .endpoint .upperHalf
  | _=>
    match s.splitOn ":" with
    | [a,b,f]=>return .mixed (←readQuotient a) (←readQuotient b) (←readQuotient f)
    | _=>none
def readSlab (s : String):Option Slab:=do
  match s.splitOn "," with
  | [endAt,p,a,b]=>
    let piece←match p with | "l"=>some Piece.low | "h"=>some Piece.high | "c"=>some Piece.crossing | _=>none
    return ⟨←readQuotient endAt,piece,←readSlabRule a,←readSlabRule b⟩
  | _=>none
def readMultipliers : List ℚ→Option Multipliers
  | [b,k,a,e,v]=>some ⟨b,k,a,e,v⟩
  | _=>none
def readJoint (s : String):Option JointRecord:=do
  let parse (t : String):=(t.splitOn ",").mapM readQuotient
  match s.splitOn ";" with
  | [b,en,params,a,c,f,g,h,n]=>
    let fixed←match f with | "1"=>some true | "0"=>some false | _=>none
    return ⟨←readDirectBox (←parse b),←readParameters (←readRationalPanel (←parse en)) (←parse params),
      ←readMultipliers (←parse a),←readMultipliers (←parse c),fixed,
      ←(g.splitOn "@").mapM readSlab,←(h.splitOn "@").mapM readSlab,←n.toNat?⟩
  | _=>none

def readJoints (s : String):=(s.splitOn "|").mapM readJoint
def jointTableCheck (s : String) (size : ℕ):Bool:=
  match readJoints s with
  | some rows=>decide (rows.length=size) && rows.all JointRecord.test
  | none=>false

theorem decoded_joint_table {s : String} {size : ℕ} (ok : jointTableCheck s size=true) {T : ℚ}
    (lo : bandBottom≤T) (hi : T≤bandTop):
    ∃ rows,readJoints s=some rows ∧ rows.length=size ∧ ∀ r∈rows,JointBox (T:ℝ) r.region.box:=by
  cases h : readJoints s with
  | none=>simp [jointTableCheck,h] at ok
  | some rows=>
    have guards : rows.length=size ∧ rows.all JointRecord.test=true:=by simpa [jointTableCheck,h] using ok
    exact ⟨rows,rfl,guards.1,fun r hr=>archived_terminal_sound .cached r.region r.energy r.left r.right
      r.fixed r.residual r.absolute r.cells (List.all_eq_true.mp guards.2 r hr) lo hi⟩
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.decoded_joint_table
