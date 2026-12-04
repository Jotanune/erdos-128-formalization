import Main_ColoredPacketAmounts
import Main_ColoredGramOrbitData
import Main_ColoredFlagPositions
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

inductive Stage where | noRoot | pairRoot | fourRoot deriving Inhabited,DecidableEq
def Stage.shape : Stage→Shape
  | .noRoot=>shape0 | .pairRoot=>shape2 | .fourRoot=>shape4
def Stage.divisor : Stage→Int
  | .noRoot=>20 | .pairRoot=>180 | .fourRoot=>720

structure GramSlot where
  stage:Stage
  block:Nat
  width:Nat
  offset:Nat
deriving Inhabited

def shapeSlots (stage:Stage):List GramSlot:=
  (List.range stage.shape.widths.size).map (fun i=>⟨stage,i,stage.shape.widths[i]?.getD 0,
    stage.shape.offsets[i]?.getD gramAtlas.factors.size⟩)

def rawSlots:List GramSlot:=shapeSlots .noRoot++shapeSlots .pairRoot++shapeSlots .fourRoot

def upperCoordinates (n:Nat):List (Fin n×Fin n):=(List.finRange n).flatMap (fun i=>
  ((List.finRange n).filter (i≤·)).map (fun j=>(i,j)))

def GramSlot.entries (s:GramSlot) (L:Weights) (scale:Int):List Entry:=
  ((upperCoordinates s.width).map (fun (i,j)=>
    let g:=gramNumerator L i j
    ⟨s.offset+packed s.width i j,if i=j then g else 2*g,s.stage.divisor*scale*scale⟩)).reverse

def entryKey (e:Entry):Nat×Int×Int:=(e.coordinate,e.numerator,e.denominator)

theorem entryKey_injective : Function.Injective entryKey:=by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  simp only [entryKey,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩:=h
  rfl

def GramSlot.factor (s:GramSlot) (line:String):Option (Int×Weights):=do
  let [head,packed]:=line.splitOn "@" | none
  let [off,n,d,S]←ints head | none
  let v←parseInts packed
  guard (off=s.offset ∧ n=s.width ∧ d=s.stage.divisor ∧ 0<S ∧ v.size=tri s.width)
  return (S,v)

def GramSlot.check (s:GramSlot) (line:String):Bool:=
  match s.factor line,gramLine line with
  | some (scale,L),some actual=>(actual.map entryKey)==((s.entries L scale).map entryKey)
  | _,_=>false

def checkedGrams (ss:String):Bool:=
  let lines:=items ss "|"
  rawSlots.length==lines.length && (rawSlots.zip lines).all (fun (g,l)=>g.check l)

theorem GramSlot.original_entries (s:GramSlot) (line:String) (ok:s.check line=true):
    ∃ (scale:Int) (L:Weights),s.factor line=some (scale,L) ∧ gramLine line=some (s.entries L scale):=by
  cases h:s.factor line with
  | none=>simp [GramSlot.check,h] at ok
  | some p=>
    rcases p with ⟨scale,L⟩
    cases t:gramLine line with
    | none=>simp [GramSlot.check,h,t] at ok
    | some es=>
      have same:es.map entryKey=(s.entries L scale).map entryKey:=beq_iff_eq.mp (by simpa only [GramSlot.check,h,t] using ok)
      have equal:es=s.entries L scale:=List.map_injective_iff.mpr entryKey_injective same
      exact ⟨scale,L,rfl,congrArg some equal⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.entryKey_injective
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.original_entries
