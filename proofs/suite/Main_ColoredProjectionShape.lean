import Main_ColoredLowerReader
import Main_ColoredJointRegister
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

structure ExtensionLine where
  table:Nat
  offset:Nat
  raw:Int
  common:Int
  multiplier:Int
  caps:Weights
  weights:Weights
  prices:Weights

def readExtension (l:String):Option ExtensionLine:=do
  let [head,top,ws,ps]:=l.splitOn "@" | none
  let [table,offset,raw,common,multiplier]←ints head | none
  guard (0≤table ∧ 0≤offset)
  return ⟨table.toNat,offset.toNat,raw,common,multiplier,←parseInts top,←parseInts ws,←parseInts ps⟩

def ExtensionLine.priced (l:ExtensionLine) (tables:Array (Option LowerTable)):Option (List Entry):=do
  let t←tables[l.table]?.join
  guard (projectionWeights l.weights t.rowDiv l.prices l.multiplier l.common)
  projectionEntries l.offset l.raw l.common l.caps t.owners t.cols l.prices

def extensionFits (tab:Nat) (l:String):Bool:=
  match readExtension l with
  | none=>false
  | some p=> let five:=tab%2==0
             p.table==tab && p.offset==(if five then 2680 else 2624) && p.raw==(if five then 6 else 30) &&
             p.caps.size==(if five then 212 else 56)

def extensionProgram (k:Fin 17):Bool:=
  let first:=if k=2 || k=3 then 0 else 2
  match items (archivedPacket k).lower "|" with
  | [a,b]=>extensionFits first a && extensionFits (first+1) b
  | _=>false

theorem projection_programs : ∀ i:Fin 17,extensionProgram i=true := by native_decide

theorem priced_extension (l:String) (tables:Array (Option LowerTable)):
    lowerLine tables l=(readExtension l).bind (fun v=>v.priced tables):=by
  rcases h:l.splitOn "@" with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|rest⟩⟩⟩⟩ <;> simp only [lowerLine,readExtension,h] <;> try rfl
  cases v:ints a with
  | none=>rfl
  | some vs=>
    rcases vs with _|⟨q,_|⟨x,_|⟨p,_|⟨m,_|⟨z,_|rest⟩⟩⟩⟩⟩ <;> try rfl
    by_cases valid:0≤q ∧ 0≤x
    · simp only [guard,valid,if_true,pure,Pure.pure,Option.bind_some]
      cases y:tables[q.toNat]? with
      | none=>cases hb:parseInts b <;> cases hc:parseInts c <;> cases hd:parseInts d <;> simp [ExtensionLine.priced,valid,y,hb,hc,hd,guard,Alternative.failure]
      | some t=>cases t <;> cases hb:parseInts b <;> cases hc:parseInts c <;> cases hd:parseInts d <;> simp [ExtensionLine.priced,valid,y,hb,hc,hd,guard,Alternative.failure]
    · simp [guard,valid,Alternative.failure]
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.projection_programs
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.priced_extension
