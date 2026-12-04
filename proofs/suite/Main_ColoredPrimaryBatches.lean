import Main_ColoredCachedBase
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

@[noinline] def shortKey (a:ColourSix):Nat:=
  64*binary [a.2 0 1,a.2 0 2,a.2 0 3,a.2 0 4,a.2 0 5,a.2 1 2,a.2 1 3,a.2 1 4,a.2 1 5,a.2 2 3,a.2 2 4,a.2 2 5,a.2 3 4,a.2 3 5,a.2 4 5]+binary [a.1 0,a.1 1,a.1 2,a.1 3,a.1 4,a.1 5]

theorem short_key_real (a:ColourSix):shortKey a=graphKey a:=rfl

@[noinline] def shortPerm (a:ColourSix) (p:Nat):Nat:=
  let f:=archive.mapF p
  let perm:=Array.ofFn f
  shortKey (pullLabels a (fun i=>perm[i.val]?.getD 0))

theorem short_perm_real (a:ColourSix) (p:Nat):shortPerm a p=graphKey (pullLabels a (archive.mapF p)):=by
  simp [shortPerm,short_key_real]

def primaryBatched (k:Fin 1031) (c:Column):Bool:=
  let a:=cached (archive.plain k)
  let keys:=(List.range 720).map (shortPerm a)
  histogram 23715 (primaryRaw c)==histogram 23715 (weightedWords (compressWords keys) keyLabel)

theorem batched_primary (k:Fin 1031) (c:Column):primaryBatched k c=primaryCheck c (archive.plain k):=by
  rw [←primary_compression]
  have keys:shortPerm (archive.plain k)=(fun p=>graphKey (pullLabels (archive.plain k) (archive.mapF p))):=funext (short_perm_real _)
  have rows:keyLabel=(fun u=>fastPrimaryLabel (keyGraph u)):=funext key_label
  simp only [primaryBatched,compressedPrimary,cached_eq,keys,rows]

theorem batched_plain_blocks (a b:Nat):
    columnBlock plainColumns primaryBatched a b=primaryBlock a b:=by
  have eq:primaryBatched=(fun k c=>primaryCheck c (archive.plain k)):=funext (fun k=>funext (batched_primary k))
  rw [eq];rfl

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.short_key_real
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.short_perm_real
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.batched_primary
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.batched_plain_blocks
