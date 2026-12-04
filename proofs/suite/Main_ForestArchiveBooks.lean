import Main_ForestArchiveRegistry
import Main_ForestDirectCorTreeDecode
namespace SparseHalfSuite.Cuts.Archive
open Forest DirectPanels DirectPanels.Correlated

def clipBook (s : String) (n : ℕ) (passed : clipTable s n=true) : Array CertifiedBox :=
  match h : readClipTable s with
  | none => #[]
  | some rows =>
    (rows.attach.map (fun entry => (⟨entry.val.1, by
      intro T lo hi
      apply clip_table_terminal passed h entry.property _ lo hi
      exact fun _ => ⟨le_rfl,le_rfl⟩⟩ : CertifiedBox))).toArray

def verifiedNumeric (item : NumericLeaf) : Option CertifiedBox :=
  if h : item.test=true then some (fromNumeric item h) else none

def readBox (s : String) : Option OuterRecord := do readDirectBox (←readClipFractions s)

def resolve (clips : Array CertifiedBox) (s : String) : Option CertifiedBox := do
  match s.splitOn "@" with
  | ["c",i] => clips[← i.toNat?]?
  | ["o",r] => verifiedNumeric (.outer (← readBox r))
  | ["p",r] => verifiedNumeric (.pureMoment (← readBox r))
  | ["n",r,w] => verifiedNumeric (.neighbour (← readBox r) (←readClipNeighbour w))
  | ["d",r] => verifiedNumeric (.direct (← readDirectRow r))
  | ["t",r,ops] =>
    let (b,g) ← readClipRow (r++"@"++ops)
    if h : g.check b=true then return ⟨b,fun l u => clip_tree_terminal g b h l u⟩ else none
  | _ => none

/-- Each position is an original event number. Internal positions are empty. -/
def indexedBook (start : ℕ) (clips : Array CertifiedBox) (hints : String) : ℕ→Option CertifiedBox :=
  let slots := (hints.splitOn "#").toArray.map (resolve clips)
  fun event => if start≤event then (slots[event-start]?).join else none

def lowerChecked (book : ℕ→Option CertifiedBox) (data : String) : Bool :=
  match readForest data with
  | some (l,_) => l.matchIndex book (forestRoot false)
  | none => false

theorem lower_checked {s : String} (book : ℕ→Option CertifiedBox) (h : lowerChecked book s=true)
    {t r : Shape} (decoded : readForest s=some (t,r)) {T : ℚ}
    (lo : bandBottom≤T) (hi : T≤bandTop) :
    AllLeaves (fun b _ => MixedBox (T:ℝ) b) (forestRoot false) (t.partition (forestRoot false)) :=
  index_sound t book _ (by simpa only [lowerChecked,decoded] using h) lo hi
end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.lower_checked
