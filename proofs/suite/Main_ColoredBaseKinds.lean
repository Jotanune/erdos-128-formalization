import Main_ColoredBooleanCuts
import Main_ColoredBooleanAnchors
import Main_ColoredBooleanQuota
import Main_ColoredFlagEncoder
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

/-- All 28 primitive columns of the original linear base are evaluated at a
common integer scale. Prefix flags select the row; the last draws price it. -/
def cutMove (mode:ColourMove) (a:ColourSix):Int:=
  if needsEdge mode && !a.2 0 1 then 0 else
    deltaNumerator (a.2 4 5) (a.1 4) (a.1 5)
      (recolour mode (a.1 4) (a.2 0 4) (a.2 1 4))
      (recolour mode (a.1 5) (a.2 0 5) (a.2 1 5))

def baseValue (q:Fin 28) (a:ColourSix):Int:=
  let col:=a.1
  let e:=a.2
  let pair (k:PairKind):Int:=40000*(pairNumerator k (col 4) (col 5) (e 4 5):Int)
  match q.val with
  | 0=>pair .one
  | 1=>pair .xx
  | 2=>pair .yy
  | 3=>2*pair .xy
  | 4=>pair .total
  | 5=>40000*flagBit (e 4 5 && col 4 && col 5)
  | 6=>pair .internal
  | 7=>pair .large
  | 8=>pair .crossing
  | 9=>80000
  | 10=>80000*flagBit (col 5)
  | 11=>80000*moveNumerator (e 0 5) (col 0==col 5)
  | 12=>32*degreeNumerator (e 0 5)
  | 13=>40000*cutMove .left a
  | 14=>40000*cutMove .right a
  | 15=>40000*cutMove .neighbour a
  | 16=>40000*cutMove .unionPair a
  | 17=>20000*edgeSplitNumerator (e 0 1) (e 4 5) (col 4==col 5) (e 0 4) (e 1 4) (e 0 5) (e 1 5)
  | 18=>40000*cutMove .oppositeLR a
  | 19=>40000*cutMove .oppositeRL a
  | 26=>10000*quotaNumerator (e 0 1) (col 0) (col 1) (col 2) (col 3)
  | 27=>80000*flagBit (!col 2 && !col 3)
  | _=>anchorNumerator ⟨(q.val-20)%6,Nat.mod_lt _ (by decide)⟩ (e 0 4) (col 4) (e 0 5) (col 5) (e 4 5)

def baseFlags:Fin 28→Fin 9:=
  ![0,0,0,0,0,0,0,0,0,1,1,2,2,3,3,3,4,5,6,7,3,3,3,3,3,3,8,8]

def shift2 (a:Fin 2):Fin 6:=⟨4+a.val,by omega⟩
def first4 (a:Fin 4):Fin 6:=⟨a.val,by omega⟩
def first5 (a:Fin 5):Fin 6:=⟨a.val,by omega⟩

structure BaseAtlas where
  rows:Array Weights
  starts:Array Nat
  factors:Weights

def BaseAtlas.labelled (b:BaseAtlas) (a:ColourSix):Column:=
  let f4:=cutDown a first4
  let f5:=cutDown a first5
  let f2:=cutDown a shift2
  let fields:Fin 9→Nat:= ![f4,f5,f5,f4,f4,f4,f4,f4,f2]
  (List.finRange 28).filterMap (fun n=>do
    let shape:=(baseFlags n).val
    let selector←b.rows[shape]?
    let v←key selector (fields (baseFlags n))
    let off←b.starts[n.val]?
    let z:=baseValue n a
    if z=0 then none else some (off+v,z))

def BaseAtlas.normalized (b:BaseAtlas) (raw:Column):Column:=
  raw.filterMap (fun (j,v)=>
    let f:=atW b.factors j
    if f=0 then none else some (j,f*v))

theorem move_normalization (mode:ColourMove) (a:ColourSix) (i:Fin 28)
    (code:i.val=13 ∧ mode=.left ∨ i.val=14 ∧ mode=.right ∨ i.val=15 ∧ mode=.neighbour ∨
      i.val=16 ∧ mode=.unionPair ∨ i.val=18 ∧ mode=.oppositeLR ∨ i.val=19 ∧ mode=.oppositeRL):
    (baseValue i a:ℝ)/80000=(cutMove mode a:ℝ)/2:=by
  rcases code with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;>
    simp [baseValue,h] <;> ring

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.move_normalization
