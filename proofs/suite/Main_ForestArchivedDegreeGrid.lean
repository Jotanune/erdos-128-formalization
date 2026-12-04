import Main_ForestDegreeSlabs
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

structure Slab where
  endAt : ℚ
  piece : Piece
  lowRule : SlabRule
  highRule : SlabRule

def Slab.check (g : Slab) (m : Method (n:=15)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (box : Fin 15→QInterval) (lo : ℚ): Bool:=
  (((decide (lo≤g.endAt) && g.piece.eligible (box 3) lo g.endAt) &&
    g.lowRule.accept m w o J H fixed false g.piece box lo g.endAt) &&
    g.highRule.accept m w o J H fixed true g.piece box lo g.endAt)

def walkSlabs (accept : ℚ→Slab→Bool) (top : ℚ) (lo : ℚ) : List Slab→Bool
  | []=>false
  | g::gs=>accept lo g && (decide (top≤g.endAt) || walkSlabs accept top g.endAt gs)

theorem locate_slab (accept : ℚ→Slab→Bool) (top : ℚ) (gs : List Slab) (lo : ℚ) (d : ℝ)
    (first : (lo:ℝ)≤d) (last : d≤(top:ℝ)) (ok : walkSlabs accept top lo gs=true) :
    ∃ a g,accept a g=true ∧ (a:ℝ)≤d ∧ d≤(g.endAt:ℝ):=by
  induction gs generalizing lo with
  | nil=>simp [walkSlabs] at ok
  | cons g rest ih=>
    simp only [walkSlabs,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases le_or_gt d (g.endAt:ℝ) with left|right
    · exact ⟨lo,g,ok.1,first,left⟩
    · rcases ok.2 with done|tail
      · exact False.elim (right.not_ge (last.trans (Rat.cast_le.mpr done)))
      · exact ih g.endAt right.le tail

def domainTop (box : Fin 15→QInterval):ℚ:=alphaHi box/2

def archivedGrid (m : Method (n:=15)) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab):Bool:=
  let box:=baseBox b
  decide (0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (fun lo g=>decide (0≤lo) && g.check m w o J H fixed box lo) (domainTop box) 0 gs

theorem grid_degree_receipt (m : Method (n:=15)) (b : OuterRecord) (w : Multipliers)
    (o : ForestObservable) (J H : ℚ) (fixed : Bool) (gs : List Slab)
    (ok : archivedGrid m b w o J H fixed gs=true) {T x z i L D : ℝ}
    (inside : BoxContains (baseBox b) (entries b T x z i L)) :
    degreeReceipt w o (cutAt T x z i L J H D) (if fixed then (b.ih:ℝ) else i):=by
  let box:=baseBox b
  let a:=cutAt T x z i L J H D
  simp only [archivedGrid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have yp : 0<(box 12).lo:=ok.1.2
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
  simp only [Slab.check,Bool.and_eq_true,decide_eq_true_eq] at passed
  obtain ⟨non,⟨⟨⟨_,split⟩,left⟩,right⟩⟩:=passed
  cases high with
  | false=>
    exact physical_rule g.lowRule m w o J H fixed false g.piece box b T x z i L D d lo g.endAt inside
      ⟨non,ok.1.1,yp⟩ ⟨dl,du⟩ split left span
  | true=>
    exact physical_rule g.highRule m w o J H fixed true g.piece box b T x z i L D d lo g.endAt inside
      ⟨non,ok.1.1,yp⟩ ⟨dl,du⟩ split right span

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.locate_slab
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.grid_degree_receipt
