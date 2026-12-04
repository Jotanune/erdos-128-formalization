import Main_ForestCenteredCoordinates
import Main_ForestArchivedDegreeGrid
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic

def currentCap (b : OuterRecord) (fixed : Bool):Option ℚ:=if fixed then some b.ih else none

def rawBounds (b : OuterRecord) (lo hi : ℚ):Fin 6→QInterval:=
  ![⟨b.xl,b.xh⟩,⟨b.zl,b.zh⟩,⟨b.ll,b.lh⟩,⟨bandBottom,bandTop⟩,⟨b.il,b.ih⟩,
    hingeSpan (baseBox b 3) lo hi]

def rawHinge (p : Piece) (q : RawTape):RawTape×RawTape:=
  match p with
  | .low=>(q,.const (-1))
  | .high=>(.const 0,.const 0)
  | .crossing=>(.var 5,.const 0)

theorem raw_bounds (b : OuterRecord) {T : ℚ} (low : bandBottom≤T) (top : T≤bandTop)
    {x z i L d q : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (bound : (baseBox b 3).Contains q) (lo hi : ℚ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ)):
    BoxContains (rawBounds b lo hi) (rawPoint T x z i L (max 0 (q-d))):=by
  intro k
  fin_cases k
  · exact fit 0
  · exact fit 1
  · exact fit 3
  · exact ⟨Rat.cast_le.mpr low,Rat.cast_le.mpr top⟩
  · exact fit 2
  · change ((max 0 ((baseBox b 3).lo-hi):ℚ):ℝ)≤max 0 (q-d) ∧ max 0 (q-d)≤((max 0 ((baseBox b 3).hi-lo):ℚ):ℝ)
    push_cast
    exact ⟨max_le_max le_rfl (sub_le_sub bound.1 hd.2),max_le_max le_rfl (sub_le_sub bound.2 hd.1)⟩

theorem raw_hinge (p : Piece) (b : OuterRecord) (q : RawTape) (T x z i L d v : ℝ)
    (lo hi : ℚ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ)) (bound : (baseBox b 3).Contains v)
    (ok : p.eligible (baseBox b 3) lo hi=true)
    (actual : q.eval (rawPoint T x z i L (max 0 (v-d)))=v):
    let u:=rawPoint T x z i L (max 0 (v-d))
    max 0 (v-d)=(rawHinge p q).1.eval u+(rawHinge p q).2.eval u*d:=by
  intro u
  cases p with
  | low=>
    have h:hi≤(baseBox b 3).lo:=of_decide_eq_true ok
    have le:=hd.2.trans ((Rat.cast_le.mpr h).trans bound.1)
    change max 0 (v-d)=q.eval u+((-1:ℚ):ℝ)*d
    rw [actual,max_eq_right (sub_nonneg.mpr le)];push_cast;ring
  | high=>
    have h:(baseBox b 3).hi≤lo:=of_decide_eq_true ok
    have le:=bound.2.trans ((Rat.cast_le.mpr h).trans hd.1)
    change max 0 (v-d)=((0:ℚ):ℝ)+((0:ℚ):ℝ)*d
    rw [max_eq_left (sub_nonpos.mpr le)];norm_num
  | crossing=>
    change max 0 (v-d)=max 0 (v-d)+((0:ℚ):ℝ)*d
    simp

def rawRule (rule : SlabRule) (m : Method (n:=6)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (b : OuterRecord) (fixed high : Bool) (p : Piece) (lo hi : ℚ):Bool:=
  let obs:=rawObs (currentCap b fixed)
  let hinge:=rawHinge p obs.q
  let input:=obs.input w o J H hinge.1 hinge.2
  let tape:=rawBounds b lo hi
  let l:=leftPrice high lo (baseBox b 4).hi
  let u:=rightPrice high lo (baseBox b 4).lo (alphaHi (baseBox b))
  match rule with
  | .vacant=>decide (u<l)
  | .endpoint a=>choiceCheck a m w o high input tape lo hi
  | .mixed A B F=>mixedCheck m (intercept w o high input) (slope w o high input) tape lo hi l u A B F

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.raw_bounds
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.raw_hinge
