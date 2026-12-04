import Main_ForestVectorTables
import Main_ForestArchiveFamilyTail
namespace SparseHalfSuite.Cuts.Archive
open Forest DirectPanels DirectPanels.DegreeTape

def vectorBook (strong : Bool) (s : String) (n : ℕ) (h : vectorTable strong s n=true) :
    Array CertifiedBox :=
  match eqn : readJoints s with
  | none=>#[]
  | some rows=>certifiedRows rows JointRecord.region (by
    intro r member T lo hi
    have passed : frozenTable strong s n=true:=by simpa only [vector_table_agrees] using h
    exact joint_box_mixed (frozen_table_terminal passed eqn member lo hi))

def cellPair (j : Fin 4) := Shape.split j (.leaf 0 'a') (.leaf 1 'a')

def twoPayments (left right : CertifiedBox) (e : ℕ) : Option CertifiedBox :=
  some (if e=0 then left else right)

def pairCheck (box : OuterRecord) (j : Fin 4) (left right : CertifiedBox) :=
  (cellPair j).matchIndex (twoPayments left right) box.box

theorem pair_sound (box : OuterRecord) (j : Fin 4) (left right : CertifiedBox)
    (pass : pairCheck box j left right=true) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    MixedBox (T:ℝ) box.box := by
  have covers:=index_sound (cellPair j) (twoPayments left right) box.box pass lo hi
  intro x z i L point outer pure neigh
  obtain ⟨_,_,p,usable⟩:=cover _ box.box covers point
  exact usable x z i L p outer pure neigh

def pairLookup (book : Array CertifiedBox) (r : OuterRecord × Fin 4 × ℕ × ℕ) : Option CertifiedBox := do
  let a←book[r.2.2.1]?
  let b←book[r.2.2.2]?
  if ok : pairCheck r.1 r.2.1 a b=true then
    some ⟨r.1,fun lo hi=>pair_sound r.1 r.2.1 a b ok lo hi⟩
  else none

def pairInto (r : OuterRecord) (j : Fin 4) (left right : Option CertifiedBox) : Array CertifiedBox :=
  match left,right with
  | some a,some b=>
    if ok : pairCheck r j a b=true then #[⟨r,fun lo hi=>pair_sound r j a b ok lo hi⟩] else #[]
  | _,_=>#[]

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.pair_sound
