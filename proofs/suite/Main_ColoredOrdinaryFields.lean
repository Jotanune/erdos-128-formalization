import Main_ColoredReferenceNumerators
import Main_ColoredGeoKinds
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

inductive OrdinaryPrimitive where
  | root (k:Fin 4) (s partner edge:Bool)
  | parity
  | cubic (other:Bool)
  | reference (two adjacent center other:Bool)
  | wedge (inside:Bool)
  | auxiliary (q:Fin 8)

def extraBits (q:Fin 8) (a:ColourSix):Int:=
  let cycle:=flagBit (cycleOnLarge a)
  let count:=flagBit (a.2 0 5)+flagBit (a.2 1 5)+flagBit (a.2 2 5)+flagBit (a.2 3 5)+flagBit (a.2 4 5)
  let overlap:=flagBit (!a.1 0 && !a.1 1 && a.1 2 && a.2 0 2 && a.2 1 2)
  match q.val with
  | 0=>cycle
  | 1=>cycle*flagBit (a.1 5)*count
  | 2=>overlap*flagBit (a.2 0 1)
  | 3=>overlap
  | 4=>cycle*flagBit (a.1 5)
  | 5=>flagBit (a.1 0 && a.1 1)
  | 6=>flagBit (a.1 0 && !a.1 1)
  | _=>flagBit (!a.1 0 && !a.1 1)

def OrdinaryPrimitive.num (k:OrdinaryPrimitive) (a:ColourSix):Int:=
  match k with
  | .root i s p e=>rootedUnits i s p e a
  | .parity=>parityUnits a
  | .cubic other=>cubicUnits other a
  | .reference t adj c o=>referenceUnits t adj c o a
  | .wedge inside=>wedgeUnits inside a
  | .auxiliary q=>50000000*extraBits q a

noncomputable def OrdinaryPrimitive.field (k:OrdinaryPrimitive) (a:ColourSix):ℝ:=
  match k with
  | .root i s p e=>(rootKind i).field s p e (489/20000) (919/2500) a
  | .parity=>cycleParity a
  | .cubic o=>cubicFeature o (489/20000) a
  | .reference t e c o=>referenceFeature t e c o (489/20000) a
  | .wedge i=>wedgeFeature i a
  | .auxiliary q=>(extraBits q a:ℝ)

theorem OrdinaryPrimitive.cast_num (k:OrdinaryPrimitive) (a:ColourSix):(k.num a:ℝ)/50000000=k.field a:=by
  cases k with
  | root i s p e=>exact rooted_exact i s p e a
  | parity=>exact parity_exact a
  | cubic o=>exact cubic_exact o a
  | reference t e c o=>exact reference_exact t e c o a
  | wedge t=>exact wedge_exact t a
  | auxiliary q=>simp [num,field]

structure OrdinaryAtlas where
  rows:List (Nat×OrdinaryPrimitive)
  factors:Weights

def OrdinaryAtlas.labelled (g:OrdinaryAtlas) (a:ColourSix):Column:=(0,1)::g.rows.filterMap (fun (j,k)=>
  let n:=k.num a
  if n=0 then none else some (j,n))

def OrdinaryAtlas.normalized (g:OrdinaryAtlas) (c:Column):Column:=
  c.filterMap (fun (j,v)=>
    let f:=atW g.factors j
    if f=0 then none else some (j,f*v))
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.OrdinaryPrimitive.cast_num
