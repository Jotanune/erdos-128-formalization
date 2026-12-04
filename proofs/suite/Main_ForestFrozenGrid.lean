import Main_ForestFrozenPieces
import Main_ForestCenteredTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def outerDegreeEnd (p : Piece) (lo hi top : ℚ) : ℚ × ℚ :=
  match p with
  | .low | .high => (0,top)
  | .crossing => (lo,hi)

def frozenCell (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (storedLow storedHigh : FrozenPiece)
    (lo : ℚ) (g : Slab) : Bool :=
  let box:=baseBox b
  let range:=outerDegreeEnd g.piece lo g.endAt (domainTop box)
  let piece:=match g.piece with
    | .low=>storedLow | .high=>storedHigh
    | .crossing=>freezePiece .crossing b w o J H fixed lo g.endAt
  let check side r:=piece.testSide side r (leftPrice side lo (box 4).hi)
    (rightPrice side lo (box 4).lo (alphaHi box)) lo g.endAt
  decide (0≤lo ∧ range.1≤lo ∧ lo≤g.endAt ∧ g.endAt≤range.2) &&
    g.piece.eligible (box 3) lo g.endAt && check false g.lowRule && check true g.highRule

def frozenCellSpec (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ) (g : Slab) : Bool :=
  let range:=outerDegreeEnd g.piece lo g.endAt (domainTop (baseBox b))
  let check side r:=wideRawRule r (.centered [0,1,2]) w o J H b fixed side g.piece lo g.endAt range.1 range.2
  decide (0≤lo ∧ range.1≤lo ∧ lo≤g.endAt ∧ g.endAt≤range.2) &&
    g.piece.eligible (baseBox b 3) lo g.endAt && check false g.lowRule && check true g.highRule

theorem frozen_cell_eq (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ) (g : Slab) :
    frozenCell b w o J H fixed (freezePiece .low b w o J H fixed 0 (domainTop (baseBox b)))
      (freezePiece .high b w o J H fixed 0 (domainTop (baseBox b))) lo g =
      frozenCellSpec b w o J H fixed lo g := by
  rcases g with ⟨endAt,p,a,c⟩
  cases p <;> simp only [frozenCell,frozenCellSpec,outerDegreeEnd,frozen_piece_rule]

def frozenGrid (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab) : Bool :=
  let box:=baseBox b
  let top:=domainTop box
  let low:=freezePiece .low b w o J H fixed 0 top
  let high:=freezePiece .high b w o J H fixed 0 top
  decide (3/8≤b.xl ∧ 0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (frozenCell b w o J H fixed low high) top 0 gs

theorem frozen_grid_receipt (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab)
    (ok : frozenGrid b w o J H fixed gs=true) {T : ℚ} {x z i L D : ℝ}
    (lower : bandBottom≤T) (upper : T≤bandTop) (fit : InBox (coord4 x z i L) b.box)
    (inside : BoxContains (baseBox b) (entries b T x z i L)) :
    degreeReceipt w o (cutAt T x z i L J H D) (if fixed then (b.ih:ℝ) else i):=by
  let box:=baseBox b
  let a:=cutAt T x z i L J H D
  simp only [frozenGrid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have start : ((3/8:ℚ):ℝ)≤(b.xl:ℝ):=Rat.cast_le.mpr ok.1.1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at start
  have corner : (3/8:ℝ)≤x:=start.trans (fit 0).1
  have yp : 0<(box 12).lo:=ok.1.2.2
  have yl : ((box 12).lo:ℝ)≤a.y:=(inside 12).1
  have cap:(3673/10000:ℝ)/a.y≤(alphaHi box:ℝ):=by
    unfold alphaHi;push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (Rat.cast_pos.mpr yp) yl
  apply degree_receipt_of_tests
  intro d dn dc high span
  have endAt : d≤(domainTop box:ℝ):=by
    change d≤((3673/10000)/a.y)/2 at dc
    unfold domainTop;push_cast;linarith only [cap,dc]
  obtain ⟨lo,g,passed,dl,du⟩:=locate_slab _ _ gs 0 d (by simpa using dn) endAt ok.2
  rw [frozen_cell_eq] at passed
  simp only [frozenCellSpec,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at passed
  obtain ⟨non,rangeLo,_,rangeHi,eligible,left,right⟩:=passed
  cases high with
  | false =>
    exact wide_raw_rule_sound _ _ _ _ _ _ _ _ false _ x z i L D d _ _ _ _ ⟨rangeLo,rangeHi⟩
      lower upper corner fit inside ⟨non,ok.1.2.1,yp⟩ ⟨dl,du⟩ eligible left span
  | true =>
    exact wide_raw_rule_sound _ _ _ _ _ _ _ _ true _ x z i L D d _ _ _ _ ⟨rangeLo,rangeHi⟩
      lower upper corner fit inside ⟨non,ok.1.2.1,yp⟩ ⟨dl,du⟩ eligible right span
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_cell_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_grid_receipt
