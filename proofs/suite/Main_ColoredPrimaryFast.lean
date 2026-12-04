import Main_ColoredBooleanReferenceFast
import Main_ColoredPrimaryOrbit
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def cached {n:Nat} (a:ColourData n):ColourData n:=
  let col:=Array.ofFn a.1
  let adj:=Array.ofFn (fun i=>Array.ofFn (a.2 i))
  (fun i=>col[i.val]?.getD false,fun i j=>((adj[i.val]?).getD #[])[j.val]?.getD false)

theorem cached_eq {n:Nat} (a:ColourData n):cached a=a:=by
  rcases a with ⟨col,adj⟩
  apply Prod.ext
  · funext i;simp [cached]
  · funext i j;simp [cached]

def OrdinaryPrimitive.fast (k:OrdinaryPrimitive) (a:ColourSix):Int:=match k with
  | .reference t e c o=>referenceBool t e c o a
  | v=>v.num a

theorem fast_num (k:OrdinaryPrimitive) (a:ColourSix):k.fast a=k.num a:=by
  cases k <;> try rfl
  exact reference_fast_eq _ _ _ _ _

def fastPrimaryLabel (v:ColourSix):Column:=
  let a:=cached v
  baseAtlas.labelled a++geoAtlas.labelled a++((0,1)::ordinaryAtlas.rows.filterMap (fun (j,k)=>
    let n:=k.fast a
    if n=0 then none else some (j,n)))

theorem fast_label_eq (v:ColourSix):fastPrimaryLabel v=primaryLabel v:=by
  simp only [fastPrimaryLabel,cached_eq,fast_num,primaryLabel,OrdinaryAtlas.labelled]

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.cached_eq
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fast_num
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fast_label_eq
