import Main_ForestArchiveBooks
import Main_ForestDirectCorLinkedRows
import Main_ForestSplitDecode
import Main_ForestOuterBandAccepted
import Main_ForestPureBandAccepted
import Main_ForestNeighbourBandAccepted
namespace SparseHalfSuite.Cuts.Archive
open Forest NeighbourExpressions DirectPanels DirectPanels.Correlated DirectPanels.DegreeTape

def certifiedRows {α : Type} (rows : List α) (region : α→OuterRecord)
    (law : ∀ a∈rows, ∀ {T : ℚ}, bandBottom≤T→T≤bandTop→MixedBox (T:ℝ) (region a).box) :
    Array CertifiedBox :=
  (rows.attach.map (fun v=>(⟨region v.val,law v.val v.property⟩ : CertifiedBox))).toArray

def outerBook := certifiedRows ForestOuterAccepted.records id (by
  intro b mem T lo hi x z i L point outer _ _
  exact False.elim (OuterBand.all_thresholds b mem lo hi point outer))

def pureBook := certifiedRows ForestPureAccepted.records id (by
  intro b mem T lo hi x z i L point outer pure _
  exact False.elim (PureBand.all_thresholds b mem lo hi point outer pure))

def neighbourBook := certifiedRows ForestNeighbourBandAccepted.records Prod.fst (by
  intro bw mem T lo hi x z i L point outer _ need
  have check:=List.all_eq_true.mp ForestNeighbourBandAccepted.all_excluded bw mem
  exact False.elim (neighbour_band_sound bw.1 T bw.2 lo hi check point outer need))

def directRows (rows : List DirectRow) (h : rows.all DirectRow.check=true) : Array CertifiedBox :=
  certifiedRows rows DirectRow.region (by
    intro r mem T lo hi
    exact joint_box_mixed (direct_row_covers h mem (fun _=>⟨le_rfl,le_rfl⟩) lo hi))

def directBook (s : String) (n : ℕ) (h : directTableCheck s n=true) : Array CertifiedBox :=
  match eqn : readDirectTable s with
  | none => #[]
  | some rows => directRows rows (by
    have q : rows.length=n ∧ rows.all DirectRow.check=true := by simpa [directTableCheck,eqn] using h
    exact q.2)

def finalBook (s : String) (n : ℕ) (h : finalTable s n=true) : Array CertifiedBox :=
  match eqn : readDirectTable s with
  | none => #[]
  | some rows => certifiedRows rows DirectRow.region (by
    intro r mem T lo hi
    exact joint_box_mixed (table_leaf h eqn mem (fun _=>⟨le_rfl,le_rfl⟩) lo hi))

def fastBook (s : String) (n : ℕ) (h : fastTable s n=true) : Array CertifiedBox :=
  match eqn : readDirectTable s with
  | none => #[]
  | some rows => certifiedRows rows DirectRow.region (by
    intro r mem T lo hi
    have q : rows.length=n ∧ rows.all fastAccepts=true := by simpa [fastTable,eqn] using h
    have good:=List.all_eq_true.mp q.2 r mem
    exact joint_box_mixed (certificate_leaf r (by simp [anyAccepts,good]) lo hi))

def splitBook (s : String) (n : ℕ) (h : splitTableCheck s n=true) : Array CertifiedBox :=
  match eqn : readPanelForest s with
  | none => #[]
  | some rows => certifiedRows rows Prod.fst (by
    intro r mem T lo hi
    obtain ⟨rs,hr,_,law⟩:=decoded_split_table h lo hi
    rw [eqn] at hr
    cases hr
    exact joint_box_mixed (law r mem))

def linkedBook (s : String)
    (h : ∀ {b t}, readLinked s=some (b,t)→ ∀ {T : ℚ}, bandBottom≤T→T≤bandTop→MixedBox (T:ℝ) b.box) :
    Array CertifiedBox :=
  match eqn : readLinked s with
  | none=>#[]
  | some (b,_)=>#[⟨b,h eqn⟩]

theorem direct_rows_size (r : List DirectRow) (h : r.all DirectRow.check=true) :
    (directRows r h).size=r.length := by simp [directRows,certifiedRows]

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.direct_rows_size
