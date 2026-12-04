import Main_ForestCenteredRule
import Main_ForestArchivedDegreeTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def rawSlabCheck (g : Slab) (m : Method (n:=6)) (b : OuterRecord) (w : Multipliers)
    (o : ForestObservable) (J H : ℚ) (fixed : Bool) (lo : ℚ): Bool:=
  (((decide (lo≤g.endAt) && g.piece.eligible (baseBox b 3) lo g.endAt) &&
    rawRule g.lowRule m w o J H b fixed false g.piece lo g.endAt) &&
    rawRule g.highRule m w o J H b fixed true g.piece lo g.endAt)

def rawGrid (m : Method (n:=6)) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab):Bool:=
  let box:=baseBox b
  decide (3/8≤b.xl ∧ 0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (fun lo g=>decide (0≤lo) && rawSlabCheck g m b w o J H fixed lo) (domainTop box) 0 gs

theorem raw_grid_receipt (m : Method (n:=6)) (b : OuterRecord) (w : Multipliers)
    (o : ForestObservable) (J H : ℚ) (fixed : Bool) (gs : List Slab)
    (ok : rawGrid m b w o J H fixed gs=true) {T : ℚ} {x z i L D : ℝ}
    (lower : bandBottom≤T) (upper : T≤bandTop) (fit : InBox (coord4 x z i L) b.box)
    (inside : BoxContains (baseBox b) (entries b T x z i L)) :
    degreeReceipt w o (cutAt T x z i L J H D) (if fixed then (b.ih:ℝ) else i):=by
  let box:=baseBox b
  let a:=cutAt T x z i L J H D
  simp only [rawGrid,Bool.and_eq_true,decide_eq_true_eq] at ok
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
  simp only [rawSlabCheck,Bool.and_eq_true,decide_eq_true_eq] at passed
  obtain ⟨non,⟨⟨⟨_,split⟩,left⟩,right⟩⟩:=passed
  cases high with
  | false=>
    exact raw_rule_sound g.lowRule m w o J H b fixed false g.piece x z i L D d lo g.endAt lower upper corner fit inside
      ⟨non,ok.1.2.1,yp⟩ ⟨dl,du⟩ split left span
  | true=>
    exact raw_rule_sound g.highRule m w o J H b fixed true g.piece x z i L D d lo g.endAt lower upper corner fit inside
      ⟨non,ok.1.2.1,yp⟩ ⟨dl,du⟩ split right span

def rawTerminal (m : Method (n:=6)) (b : OuterRecord) (d : PanelParameters)
    (left right : Multipliers) (fixed : Bool) (residual absolute : List Slab) (n : ℕ):Bool:=
  ((((decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 0<n) && MultipliersCheck left) &&
    MultipliersCheck right) && panelChecked b d) && (List.finRange n).all (fun k=>d.passes n k.val)) &&
    (rawGrid m b left .residual d.base.J d.base.bias fixed residual &&
     rawGrid m b right .absolute d.base.J d.base.bias fixed absolute)

theorem raw_terminal_sound (m : Method (n:=6)) (b : OuterRecord) (d : PanelParameters)
    (left right : Multipliers) (fixed : Bool) (residual absolute : List Slab) (n : ℕ)
    (ok : rawTerminal m b d left right fixed residual absolute n=true) {T : ℚ}
    (lower : bandBottom≤T) (upper : T≤bandTop) : JointBox (T:ℝ) b.box := by
  simp only [rawTerminal,MultipliersCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨reg,ord,count⟩,lp⟩,rp⟩,domain⟩,grid⟩,l,r⟩:=ok
  apply archived_joint_terminal b d left right fixed n reg ord count lp rp domain
    (fun k=>grid k (List.mem_finRange k)) lower upper
  intro x z i L fit inside
  exact ⟨raw_grid_receipt m b left .residual _ _ fixed residual l lower upper fit inside,
    raw_grid_receipt m b right .absolute _ _ fixed absolute r lower upper fit inside⟩
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.raw_grid_receipt
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.raw_terminal_sound
