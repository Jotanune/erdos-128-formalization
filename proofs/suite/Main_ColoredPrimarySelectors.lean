import Main_ColoredPrimaryFieldLaw
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def selected {a:Type} (items:List a) (key:a→Option Nat) (num:a→Int):Column:=
  items.filterMap (fun x=>do
    let j←key x
    let v:=num x
    if v=0 then none else some (j,v))

theorem selected_price {α:Type} (items:List α) (key:α→Option Nat) (num:α→Int) (j:Nat):
    incidence j (selected items key num)=(items.map (fun x=>if key x=some j then num x else 0)).sum:=by
  induction items with
  | nil=>rfl
  | cons a t ih=>
    cases eq:key a with
    | none=>simpa [selected,eq] using ih
    | some m=>
      by_cases zero:num a=0 <;> by_cases tag:m=j <;> simp [selected,eq,zero,tag,incidence] at ih ⊢ <;> exact ih

def BaseAtlas.selectedFlag (b:BaseAtlas) (a:ColourSix) (n:Fin 28):Option Nat:=
  let f4:=cutDown a first4
  let f5:=cutDown a first5
  let f2:=cutDown a shift2
  let fields:Fin 9→Nat:= ![f4,f5,f5,f4,f4,f4,f4,f4,f2]
  do let selector←b.rows[(baseFlags n).val]?
     key selector (fields (baseFlags n))

def BaseAtlas.selectedRow (b:BaseAtlas) (a:ColourSix) (n:Fin 28):Option Nat:=do
  let v←b.selectedFlag a n
  let o←b.starts[n.val]?
  return o+v

theorem base_selected (b:BaseAtlas) (a:ColourSix):
    b.labelled a=selected (List.finRange 28) (b.selectedRow a) (fun n=>baseValue n a):=by
  unfold BaseAtlas.labelled selected
  apply congrArg (fun f:(Fin 28→Option (Nat×Int))=>(List.finRange 28).filterMap f)
  funext n
  simp only [BaseAtlas.selectedRow,BaseAtlas.selectedFlag]
  cases h:b.rows[(baseFlags n).val]? with
  | none=>rfl
  | some t=>
    let f4:=cutDown a first4
    let f5:=cutDown a first5
    let f2:=cutDown a shift2
    let fs:Fin 9→Nat:= ![f4,f5,f5,f4,f4,f4,f4,f4,f2]
    let out (j:Nat):Option (Nat×Int):=if baseValue n a=0 then none else some (j,baseValue n a)
    change ((key t (fs (baseFlags n))).bind (fun v=>(b.starts[n.val]?).bind (fun o=>out (o+v))))=
      (((key t (fs (baseFlags n))).bind (fun v=>(b.starts[n.val]?).bind (fun o=>some (o+v)))).bind out)
    cases k:key t (fs (baseFlags n)) with
    | none=>rfl
    | some v=>cases w:b.starts[n.val]? <;> rfl

def GeoAtlas.selectedRow (g:GeoAtlas) (a:ColourSix) (u:Fin 9×Fin 9):Option Nat:=do
  let p←g.starts[9*u.1.val+u.2.val]?
  return p+pairTag (a.1 4) (a.1 5) (a.2 4 5)

def geoInteger (a:ColourSix) (u:Fin 9×Fin 9):Int:=
  (pairNumerator (kind u.1) (a.1 0) (a.1 1) (a.2 0 1)*pairNumerator (kind u.2) (a.1 2) (a.1 3) (a.2 2 3):Nat)

theorem geo_selected (g:GeoAtlas) (a:ColourSix):
    g.labelled a=selected coordinates (g.selectedRow a) (geoInteger a):=by
  unfold GeoAtlas.labelled selected
  apply congrArg (fun f:((Fin 9×Fin 9)→Option (Nat×Int))=>coordinates.filterMap f)
  funext u
  rcases u with ⟨i,j⟩
  cases h:g.starts[9*i.val+j.val]? <;> simp [GeoAtlas.selectedRow,geoInteger,h]

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.selected_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.base_selected
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geo_selected
