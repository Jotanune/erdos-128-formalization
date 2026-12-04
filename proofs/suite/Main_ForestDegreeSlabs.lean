import Main_ForestPhysicalDegreeBox
import Main_ForestMixedDegreePanel
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic

inductive SlabRule where
  | endpoint (a : Choice)
  | mixed (A B F : ℚ)
  | vacant

def alphaHi (box : Fin 15→QInterval):ℚ:=(3673/10000)/(box 12).lo
def SlabRule.accept (rule : SlabRule) (m : Method (n:=15)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed high : Bool) (p : Piece) (box : Fin 15→QInterval) (lo hi : ℚ):Bool:=
  let x:=(observedCut fixed).input w o J H p.hinge.1 p.hinge.2
  let tape:=slabBox box lo hi
  let l:=leftPrice high lo (box 4).hi
  let u:=rightPrice high lo (box 4).lo (alphaHi box)
  match rule with
  | .endpoint a=>choiceCheck a m w o high x tape lo hi
  | .mixed A B F=>mixedCheck m (intercept w o high x) (slope w o high x) tape lo hi l u A B F
  | .vacant=>decide (u<l)

theorem physical_rule (rule : SlabRule) (m : Method (n:=15)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed high : Bool) (p : Piece) (box : Fin 15→QInterval) (b : OuterRecord)
    (T x z i L D d : ℝ) (lo hi : ℚ) (inside : BoxContains box (entries b T x z i L))
    (bounds : 0≤lo ∧ 0<(box 4).lo ∧ 0<(box 12).lo) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ))
    (split : p.eligible (box 3) lo hi=true) (ok : rule.accept m w o J H fixed high p box lo hi=true) :
    let a:=cutAt T x z i L J H D
    let cap:=if fixed then (b.ih:ℝ) else i
    priceLower high d a.h≤priceUpper high d a.h ((3673/10000)/a.y) →
    ∃ z₀ z₁,max 0 (a.q-d)=z₀+z₁*d ∧ DegreeTests
      (degreeIntercept w.realRow o high a.r a.L (dualSlope a) (4*a.t) a.p (a.price cap) (a.slope cap)
        (allowance o w.realRow a) z₀ z₁)
      (tailQuadratic a.h (a.price cap) (a.slope cap) (4*a.t) z₀ z₁)
      (degreeSlope w.realRow o high a.r a.h) high d a.h ((3673/10000)/a.y):=by
  intro a cap span
  let v:=entries b T x z i L
  let u:=slabValues v d
  let obs:=observedCut fixed
  let input:=obs.input w o J H p.hinge.1 p.hinge.2
  let tape:=slabBox box lo hi
  have within : BoxContains tape u:=slab_contains box v inside lo hi d hd
  have phy : TrueObservations obs u a cap:=observed_cut b T x z i L J H D d fixed
  refine ⟨p.hinge.1.eval u,p.hinge.2.eval u,hinge_matches p box v inside lo hi d hd split,?_⟩
  have yl : ((box 12).lo:ℝ)≤a.y:=(inside 12).1
  have α : (3673/10000:ℝ)/a.y≤(alphaHi box:ℝ):=by
    unfold alphaHi;push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (Rat.cast_pos.mpr bounds.2.2) yl
  have rectangle:=price_rectangle high lo (box 4).lo (box 4).hi (alphaHi box) d a.h
    ((3673/10000)/a.y) bounds.1 bounds.2.1 hd.1 (inside 4).1 (inside 4).2 α
  cases rule with
  | endpoint e=>exact physical_choice m e w o high obs J H _ _ tape lo hi u within d hd a cap phy rfl rfl ok
  | vacant=>
    have empty:=of_decide_eq_true ok
    exfalso;exact (Rat.cast_lt.mpr empty).not_ge ((rectangle.1.trans span).trans rectangle.2)
  | mixed A B F=>
    have checked:=mixed_check_sound m (intercept w o high input) (slope w o high input)
      ((tail input).eval u) tape lo hi (leftPrice high lo (box 4).hi)
      (rightPrice high lo (box 4).lo (alphaHi box)) A B F u within high d a.h
      ((3673/10000)/a.y) hd rectangle.1 rectangle.2 ok
    obtain ⟨rr,LL,s,k,pp,t,C,U,h,_,zl,zu⟩:=observation_sound obs w o J H p.hinge.1 p.hinge.2 u a cap phy rfl rfl
    change DegreeTests ((intercept w o high (obs.input w o J H p.hinge.1 p.hinge.2)).eval u)
      ((tail (obs.input w o J H p.hinge.1 p.hinge.2)).eval u)
      ((slope w o high (obs.input w o J H p.hinge.1 p.hinge.2)).eval u) high d a.h _ at checked
    rw [intercept_eval,tail_eval,slope_eval,rr,LL,s,k,pp,t,C,U,h,zl,zu] at checked
    exact checked

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.physical_rule
