import Main_ForestArchiveUnion
namespace SparseHalfSuite.Cuts.Archive
open Forest

def bits (s : String) : Array Bool := (s.toList.map (· == '1')).toArray

def lit (a : Array Bool) (e : ℕ) : Bool :=
  if h : e<a.size then a[e] else false

def agreesOn (a : Array Bool) (actual : ℕ→Bool) : Bool :=
  (List.range a.size).all (fun e=>(!(lit a e)) || actual e)

theorem agreesOn_sound {a : Array Bool} {actual : ℕ→Bool} (pass : agreesOn a actual=true)
    {e : ℕ} (yes : lit a e=true) : actual e=true := by
  by_cases inside : e<a.size
  · have row:=List.all_eq_true.mp pass e (List.mem_range.mpr inside)
    simpa only [yes,Bool.not_true,Bool.false_or] using row
  · simp [lit,inside] at yes

theorem remask (p : Partition ℕ) (b : Box) {a d : ℕ→Bool} (T : ℚ)
    (imp : ∀ e, d e=true→a e=true) (original : Masked a T b p) : Masked d T b p := by
  induction p generalizing b with
  | leaf e => exact fun member=>original (imp e member)
  | split j q l r hl hr => exact ⟨hl _ original.1,hr _ original.2⟩

def UpperCover.fromBits {t : String} (original : UpperCover t) (b : Array Bool)
    (check : agreesOn b original.active=true) : UpperCover t where
  active := lit b
  physical := by
    intro l r decode T lo hi
    exact remask _ _ _ (fun _=>agreesOn_sound check) (original.physical decode lo hi)

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.agreesOn_sound
#print axioms SparseHalfSuite.Cuts.Archive.remask
