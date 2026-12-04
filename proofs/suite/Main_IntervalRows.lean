import Main_IntervalPivot
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def rowPass (cols : List ℕ) (top : Vec) (mult : Box) (a : Vec) : Vec :=
  forIn (m:=Id) cols a (fun l row=>ForInStep.yield
    (row.set! l ((SpectralReplay.get row l).sub (mult.mul (SpectralReplay.get top l)))))

theorem get_after (a : Vec) (v : Box) (l k : ℕ) (valid : l<a.size) :
    SpectralReplay.get (a.set! l v) k=(if l=k then v else SpectralReplay.get a k) := by
  by_cases e : l=k
  · subst k;simp [Array.set!,SpectralReplay.get,Array.getElem?_setIfInBounds,valid]
  · simp [Array.set!,SpectralReplay.get,Array.getElem?_setIfInBounds,e]

theorem row_pass_exact (cols : List ℕ) (top : Vec) (mult : Box) (a : Vec)
    (unique : cols.Nodup) (valid : ∀ i∈cols,i<a.size) :
    (rowPass cols top mult a).size=a.size ∧ ∀ k,SpectralReplay.get (rowPass cols top mult a) k=
    if k∈cols then (SpectralReplay.get a k).sub (mult.mul (SpectralReplay.get top k)) else SpectralReplay.get a k := by
  induction cols generalizing a with
  | nil => simp [rowPass,pure]
  | cons i cols ih =>
    let step := (SpectralReplay.get a i).sub (mult.mul (SpectralReplay.get top i))
    let next := a.set! i step
    have pair := List.nodup_cons.mp unique
    have size : next.size=a.size := Array.size_setIfInBounds
    have can := valid i (by simp)
    have rec := ih next pair.2 (fun l h=>size ▸ valid l (by simp [h]))
    have unfoldStep : rowPass (i::cols) top mult a=rowPass cols top mult next := by simp only [rowPass,List.forIn_cons,Bind.bind,pure,next,step]
    rw [unfoldStep]
    refine ⟨rec.1.trans size,fun k=>?_⟩
    rw [rec.2,get_after a step i k can]
    by_cases same : i=k
    · subst k;simp [pair.1,step]
    · simp [same,Ne.symm same]

def rectPass (rows cols : List ℕ) (pivot : Box) (j : ℕ) (top : Vec) (M : Mat) : Mat :=
  forIn (m:=Id) rows M (fun k a=>
    let row := a[k]!
    let mult := (SpectralReplay.get row j).div pivot
    ForInStep.yield (a.set! k (rowPass cols top mult row)))

def RowAt (M : Mat) (k : ℕ) : Vec := M[k]?.getD #[]

theorem read_row (M : Mat) (k : ℕ) (h : k<M.size) : RowAt M k=M[k]! := by
  rw [RowAt,getElem?_pos M k h,getElem!_pos M k h];rfl

theorem rect_pass_frame (rows cols : List ℕ) (M : Mat) (top : Vec) (j : ℕ) (pivot : Box)
    (unique : rows.Nodup) (valid : ∀ i∈rows,i<M.size) :
    (rectPass rows cols pivot j top M).size=M.size ∧ ∀ k,RowAt (rectPass rows cols pivot j top M) k=
      if k∈rows then rowPass cols top ((SpectralReplay.get (RowAt M k) j).div pivot) (RowAt M k) else RowAt M k := by
  induction rows generalizing M with
  | nil=>simp [rectPass,pure]
  | cons i rows ih =>
    let step := rowPass cols top ((SpectralReplay.get M[i]! j).div pivot) M[i]!
    let next := M.set! i step
    have pair := List.nodup_cons.mp unique
    have size : next.size=M.size := Array.size_setIfInBounds
    have can := valid i (by simp)
    have rec := ih next pair.2 (fun l h=>size ▸ valid l (by simp [h]))
    have changeM : rectPass (i::rows) cols pivot j top M=rectPass rows cols pivot j top next := by simp only [rectPass,List.forIn_cons,Bind.bind,pure,next,step]
    rw [changeM];refine ⟨rec.1.trans size,fun k=>?_⟩
    have read : RowAt next k=if i=k then step else RowAt M k := by
      by_cases e : i=k
      · subst k;simp [next,RowAt,Array.set!,Array.getElem?_setIfInBounds,can]
      · simp [next,RowAt,Array.set!,Array.getElem?_setIfInBounds,e]
    rw [rec.2,read]
    by_cases same : i=k
    · subst k;simp [pair.1,read_row M i can,step]
    · simp [same,Ne.symm same]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.get_after
#print axioms SparseHalfSuite.ReplayBounds.row_pass_exact
#print axioms SparseHalfSuite.ReplayBounds.read_row
#print axioms SparseHalfSuite.ReplayBounds.rect_pass_frame

