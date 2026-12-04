import Main_ForestArchiveFamilyBooks
import Main_ForestSupplementalBand
import Main_ForestPricedTable
namespace SparseHalfSuite.Cuts.Archive
open Forest DirectPanels DirectPanels.Correlated DirectPanels.DegreeTape

def supplementBook : Array CertifiedBox :=
  certifiedRows supplementalRecords Prod.fst (by
    rintro ⟨b,t⟩ mem T lo hi
    exact supplemental_band_sound ⟨b,t,mem,fun _=>⟨le_rfl,le_rfl⟩⟩ lo hi)

def rowBook (method : RowMethod) (s : String) (n : ℕ) (h : sharedTable method s n=true) :
    Array CertifiedBox :=
  match eqn : readJoints s with
  | none => #[]
  | some rs => certifiedRows rs JointRecord.region (by
    intro r mem T lo hi
    have q : rs.length=n ∧ rs.all method.check=true := by simpa [sharedTable,eqn] using h
    have good:=List.all_eq_true.mp q.2 r mem
    apply joint_box_mixed
    cases method with
    | plain =>
      simp only [RowMethod.check,eq_sharedTerminal] at good
      exact archived_terminal_sound .cached r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells good lo hi
    | smooth =>
      simp only [RowMethod.check,eq_sharedRawTerminal] at good
      exact raw_terminal_sound (.centered [0,1,2]) r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells good lo hi)

def parseRef (s : String) : Option (ℕ×ℕ) := do
  let [a,b] := s.splitOn ":" | none
  return (← a.toNat?,← b.toNat?)

def slotRows (s : String) := ((s.splitOn "/").map parseRef).toArray
def selectedBook (books : Array (Array CertifiedBox)) (refs : Array (Option (ℕ×ℕ))) (e : ℕ) :
    Option CertifiedBox := do
  let (a,b) ← (refs[e-1]?).join
  let block ← books[a]?
  block[b]?

theorem selected_box (books : Array (Array CertifiedBox)) (refs : Array (Option (ℕ×ℕ))) (e a b : ℕ)
    (atEvent : refs[e-1]?=some (some (a,b))) :
    selectedBook books refs e = books[a]?.bind (fun block=>block[b]?) := by
  simp [selectedBook,atEvent]

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.selected_box
