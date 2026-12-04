import Main_ForestPhysicalDegreeTape
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

inductive Piece where
  | low | crossing | high
  deriving DecidableEq

def Piece.hinge (p : Piece):Expr 15 × Expr 15:=
  match p with
  | .low=>(.var 3,.const (-1))
  | .high=>(.const 0,.const 0)
  | .crossing=>(.var 10,.const 0)

def Piece.eligible (p : Piece) (q : QInterval) (lo hi : ℚ):Bool:=
  match p with
  | .low=>decide (hi≤q.lo)
  | .high=>decide (q.hi≤lo)
  | .crossing=>true

def hingeSpan (q : QInterval) (lo hi : ℚ):QInterval:=⟨max 0 (q.lo-hi),max 0 (q.hi-lo)⟩

def slabBox (box : Fin 15→QInterval) (lo hi : ℚ) : Fin 15→QInterval:=
  Function.update box 10 (hingeSpan (box 3) lo hi)

noncomputable def slabValues (v : Fin 15→ℝ) (d : ℝ):Fin 15→ℝ:=Function.update v 10 (max 0 (v 3-d))

theorem slab_contains (box : Fin 15→QInterval) (v : Fin 15→ℝ) (bv : BoxContains box v)
    (lo hi : ℚ) (d : ℝ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ)) : BoxContains (slabBox box lo hi) (slabValues v d):=by
  intro i
  by_cases eq : i=10
  · subst i;simp only [slabBox,slabValues,Function.update_self]
    have q:=bv 3
    change (↑(max 0 ((box 3).lo-hi)):ℝ)≤max 0 (v 3-d) ∧ max 0 (v 3-d)≤(↑(max 0 ((box 3).hi-lo)):ℝ)
    push_cast
    exact ⟨max_le_max le_rfl (sub_le_sub q.1 hd.2),max_le_max le_rfl (sub_le_sub q.2 hd.1)⟩
  · simpa only [slabBox,slabValues,Function.update_of_ne eq] using bv i

theorem hinge_matches (p : Piece) (box : Fin 15→QInterval) (v : Fin 15→ℝ) (bv : BoxContains box v)
    (lo hi : ℚ) (d : ℝ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ)) (ok : p.eligible (box 3) lo hi=true) :
    max 0 (v 3-d)=p.hinge.1.eval (slabValues v d)+p.hinge.2.eval (slabValues v d)*d:=by
  have q:=bv 3
  cases p with
  | low =>
    have h:hi≤(box 3).lo:=of_decide_eq_true ok
    have le:=hd.2.trans ((Rat.cast_le.mpr h).trans q.1)
    rw [max_eq_right (sub_nonneg.mpr le)]
    change v 3-d=slabValues v d 3+((-1:ℚ):ℝ)*d
    simp [slabValues];ring
  | high =>
    have h:(box 3).hi≤lo:=of_decide_eq_true ok
    have le:=q.2.trans ((Rat.cast_le.mpr h).trans hd.1)
    rw [max_eq_left (sub_nonpos.mpr le)]
    change (0:ℝ)=((0:ℚ):ℝ)+((0:ℚ):ℝ)*d
    norm_num
  | crossing =>
    change max 0 (v 3-d)=slabValues v d 10+((0:ℚ):ℝ)*d
    simp [slabValues]

def observedCut (fixed : Bool) : Observations 15:=
  ⟨.binary .mul (.const 2) (.var 5),.var 14,.var 9,.var 3,.var 12,.var 4,.var 2,
   if fixed then .var 7 else .var 13⟩

theorem observed_cut (b : OuterRecord) (T x z i L J H D d : ℝ) (fixed : Bool) :
    TrueObservations (observedCut fixed) (slabValues (entries b T x z i L) d)
      (cutAt T x z i L J H D) (if fixed then (b.ih:ℝ) else i):=by
  have neq (a : Fin 15) (ha : a≠10) :
      slabValues (entries b T x z i L) d a=entries b T x z i L a:=Function.update_of_ne ha _ _
  cases fixed <;> simp only [TrueObservations,observedCut,Bool.false_eq_true,if_false,if_true,Expr.eval,
      BinaryOp.eval,Rat.cast_ofNat,neq _ (by decide : (5:Fin 15)≠10),neq _ (by decide : (14:Fin 15)≠10),
      neq _ (by decide : (9:Fin 15)≠10),neq _ (by decide : (3:Fin 15)≠10),neq _ (by decide : (12:Fin 15)≠10),
      neq _ (by decide : (4:Fin 15)≠10),neq _ (by decide : (2:Fin 15)≠10),neq _ (by decide : (7:Fin 15)≠10),
      neq _ (by decide : (13:Fin 15)≠10)] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.slab_contains
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.hinge_matches
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.observed_cut
