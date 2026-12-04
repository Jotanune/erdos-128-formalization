import Main_ColoredFlagEncoder
import Main_ColoredLedgerColumns
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

structure GramAtlas where
  shape0 : Shape
  shape2 : Shape
  shape4 : Shape
  factors : Weights

def Shape.observed (s:Shape) (k m:Nat) (a:ColourData (k+(m+m))) (stride:Nat):Column:=
  let root:=Fin.castAdd (m+m)
  let left:Fin (k+m)→Fin (k+(m+m)):=Fin.append root (fun j=>Fin.natAdd k (Fin.castAdd m j))
  let right:Fin (k+m)→Fin (k+(m+m)):=Fin.append root (fun j=>Fin.natAdd k (Fin.natAdd m j))
  let r:=cutDown a root
  let l:=cutDown a left
  let h:=cutDown a right
  ((s.position r l h false).toList.map (fun j=>(j,1)))++
     ((s.position r l h true).toList.map (fun j=>(stride+j,1)))

def GramAtlas.labelled (g:GramAtlas) (a:ColourSix):Column:=
  let n:=g.factors.size
  g.shape0.observed 0 3 a n++g.shape2.observed 2 2 a n++g.shape4.observed 4 1 a n

def GramAtlas.orbit (g:GramAtlas) (a:ColourSix):Column:=
  (List.range 720).flatMap (fun p=>g.labelled (pullLabels a (archive.mapF p)))

def GramAtlas.raw (g:GramAtlas) (c:Column):Column:=
  c.flatMap (fun (j,v)=>
    let f:=atW g.factors j
    if f=0 then [] else [(j,f*v),(g.factors.size+j,f*v)])

def GramAtlas.matches (g:GramAtlas) (a:ColourSix) (c:Column):Bool:=
  histogram (2*g.factors.size) (g.raw c) == histogram (2*g.factors.size) (g.orbit a)

theorem GramAtlas.orbit_counts (g:GramAtlas) (a:ColourSix) (c:Column) (ok:g.matches a c=true)
    {k:Nat} (bound:k<2*g.factors.size):incidence k (g.raw c)=incidence k (g.orbit a):=by
  have eq:=beq_iff_eq.mp ok
  have projected:=congrArg (fun (w:Weights)=>atW w k) eq
  simpa only [histogram_at _ _ bound] using projected

def GramAtlas.block (g:GramAtlas) (low count:Nat):Bool:=
  match plainColumns with
  | none=>false
  | some cols=> bounded count (fun j=>
      let k:=low+j
      if h:k<1031 then
        match cols[k]? with
        | none=>false
        | some col=>g.matches (archive.plain ⟨k,h⟩) col
      else false)

theorem GramAtlas.block_sound (g:GramAtlas) (low count:Nat) (cols:Array Column) (parsed:plainColumns=some cols)
    (ok:g.block low count=true) {j:Nat} (hj:j<count):
    ∃ (h:low+j<1031) (col:Column),cols[low+j]?=some col ∧ g.matches (archive.plain ⟨low+j,h⟩) col=true:=by
  simp only [GramAtlas.block,parsed] at ok
  have good:=((bounded_iff _ _).mp ok) j hj
  by_cases h:low+j<1031
  · simp only [h,dif_pos] at good
    cases c:cols[low+j]? with
    | none=>simp [c] at good
    | some col=>exact ⟨h,col,rfl,by simpa only [c] using good⟩
  · simp [h] at good

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramAtlas.orbit_counts
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramAtlas.block_sound
