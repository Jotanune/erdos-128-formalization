import Main_ColoredObservationKeys
import Main_ColoredPrimaryFast
import Main_ColoredMarkedOrbitData
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def compressedPrimary (k:Fin 1031) (c:Column):Bool:=
  let a:=archive.plain k
  let keys:=(List.range 720).map (fun p=>graphKey (pullLabels a (archive.mapF p)))
  histogram 23715 (primaryRaw c)==histogram 23715 (weightedWords (compressWords keys) (fun u=>fastPrimaryLabel (keyGraph u)))

def compressedMarked (k:Fin 5927) (c:Column):Bool:=
  let a:=archive.marked k
  let keys:=(List.range 720).map (fun p=>markKey (markedPull a (archive.mapF p)))
  histogram markedAtlas.factors.size (markedAtlas.normalized c)==histogram markedAtlas.factors.size
    (weightedWords (compressWords keys) (fun u=>markedAtlas.labelled (keyMark u)))

theorem primary_compression (k:Fin 1031) (c:Column):
    compressedPrimary k c=primaryCheck c (archive.plain k):=by
  unfold compressedPrimary primaryCheck primitiveOrbit
  dsimp only
  apply congrArg (fun h:Weights=>histogram 23715 (primaryRaw c)==h)
  apply count_orbits
  intro p _
  rw [decoded_graph _ (simple_pull _ (simple_archive k) _),fast_label_eq]

theorem marked_compression (k:Fin 5927) (c:Column):
    compressedMarked k c=markedAtlas.matches c (archive.marked k):=by
  unfold compressedMarked MarkAtlas.matches MarkAtlas.orbit
  dsimp only
  apply congrArg (fun h:Weights=>histogram markedAtlas.factors.size (markedAtlas.normalized c)==h)
  apply count_orbits
  intro p _
  rw [decoded_mark _ (simple_pull _ (simple_archive (archive.owner k)) _)]

def columnBlock {n:Nat} (cols:Option (Array Column)) (field:Fin n→Column→Bool) (low count:Nat):Bool:=
  match cols with
  | none=>false
  | some table=>bounded count (fun j=>
    let k:=low+j
    if h:k<n then
      match table[k]? with
      | none=>false
      | some col=>field ⟨k,h⟩ col
    else false)

theorem fast_plain_blocks (a b:Nat):
    columnBlock plainColumns compressedPrimary a b=primaryBlock a b:=by
  have eq:compressedPrimary=(fun k c=>primaryCheck c (archive.plain k)):=funext (fun k=>funext (primary_compression k))
  rw [eq];rfl

theorem fast_mark_blocks (a b:Nat):
    columnBlock markedColumns compressedMarked a b=markedAtlas.block a b:=by
  have eq:compressedMarked=(fun k c=>markedAtlas.matches c (archive.marked k)):=funext (fun k=>funext (marked_compression k))
  rw [eq];rfl
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.primary_compression
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_compression
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fast_plain_blocks
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fast_mark_blocks
