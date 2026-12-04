import Main_ColoredEfficientOrbits
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

/-- Each prefix has a fixed order of its colour and edge bits. Compiling these
small words directly avoids interpreting a list of vertex pairs on every row. -/
def short4 (a:ColourSix):Nat:=
  binary [!(a.1 0),!(a.1 1),!(a.1 2),!(a.1 3),a.2 0 1,a.2 0 2,a.2 0 3,a.2 1 2,a.2 1 3,a.2 2 3]
def short5 (a:ColourSix):Nat:=
  binary [!(a.1 0),!(a.1 1),!(a.1 2),!(a.1 3),!(a.1 4),a.2 0 1,a.2 0 2,a.2 0 3,a.2 0 4,
    a.2 1 2,a.2 1 3,a.2 1 4,a.2 2 3,a.2 2 4,a.2 3 4]
def short2 (a:ColourSix):Nat:=binary [!(a.1 4),!(a.1 5),a.2 4 5]

theorem short4_real (a:ColourSix):short4 a=cutDown a first4:=rfl
theorem short5_real (a:ColourSix):short5 a=cutDown a first5:=rfl
theorem short2_real (a:ColourSix):short2 a=cutDown a shift2:=rfl

def shapeIndex (n:Fin 28):Fin 9:=
  match n.val with
  | 9|10=>1 | 11|12=>2 | 16=>4 | 17=>5 | 18=>6 | 19=>7 | 26|27=>8
  | t=>if t<9 then 0 else 3

theorem shape_index (n:Fin 28):shapeIndex n=baseFlags n:=by fin_cases n <;> decide +kernel

@[noinline] def rowLookup (rows:Array Weights) (idx word:Nat):Option Nat:=
  rows[idx]?.bind (fun vec=>key vec word)

@[noinline] def readKeys (rows:Array Weights) (w4 w5 w2:Nat):Array (Option Nat):=
  #[rowLookup rows 0 w4,rowLookup rows 1 w5,rowLookup rows 2 w5,rowLookup rows 3 w4,
    rowLookup rows 4 w4,rowLookup rows 5 w4,rowLookup rows 6 w4,rowLookup rows 7 w4,rowLookup rows 8 w2]

theorem key_of_shape (rows:Array Weights) (w4 w5 w2:Nat) (s:Fin 9):
    ((readKeys rows w4 w5 w2)[s.val]?).join=
    (rows[s.val]?).bind (fun vs=>key vs ((![(w4),(w5),(w5),(w4),(w4),(w4),(w4),(w4),(w2)]:Fin 9→Nat) s)):=by
  fin_cases s <;> rfl

@[noinline] def prebase (b:BaseAtlas) (a:ColourSix):Column:=
  let keys:=readKeys b.rows (short4 a) (short5 a) (short2 a)
  (List.finRange 28).filterMap (fun n=>do
    let j←keys[(shapeIndex n).val]?.join
    let o←b.starts[n.val]?
    let v:=baseValue n a
    if v=0 then none else some (o+j,v))

theorem prebase_real (b:BaseAtlas) (a:ColourSix):prebase b a=b.labelled a:=by
  unfold prebase BaseAtlas.labelled
  apply congrArg (fun f:(Fin 28→Option (Nat×Int))=>(List.finRange 28).filterMap f)
  funext n
  simp only [shape_index,key_of_shape,short4_real,short5_real,short2_real]
  cases eq:b.rows[(baseFlags n).val]? <;> rfl

@[noinline] def keyLabel (word:Nat):Column:=
  let a:=cached (keyGraph word)
  prebase baseAtlas a++geoAtlas.labelled a++((0,1)::ordinaryAtlas.rows.filterMap (fun (j,k)=>
    let n:=k.fast a
    if n=0 then none else some (j,n)))

theorem key_label (word:Nat):keyLabel word=fastPrimaryLabel (keyGraph word):=by
  simp only [keyLabel,fastPrimaryLabel,prebase_real]

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.short4_real
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.short5_real
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.short2_real
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.shape_index
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.key_of_shape
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.prebase_real
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.key_label
